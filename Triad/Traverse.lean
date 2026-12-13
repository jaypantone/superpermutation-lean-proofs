import Triad.MakeNext

/-! Traversal with an arbitrary oracle for the current stopping height.
The bound on script lengths gives termination even when the oracle
changes state every time it answers a query. -/
namespace Barrier.Timeline
noncomputable section
open Job

abbrev Log := ℕ → Job
def Same (f g : Log) (n : ℕ) := ∀ i, i<n → f i=g i
def write (f : Log) (n : ℕ) (p : Job) := Function.update f n p

variable {K : Arity} {H n i b : ℕ} {f g : Log} {p r : Job}

theorem write_head (f : Log) (n : ℕ) (p : Job) : write f n p n=p :=
  by simp [write]

theorem write_prev (f : Log) (n : ℕ) (p : Job) {i : ℕ} (ln : i<n) :
    write f n p i=f i := Function.update_of_ne ln.ne _ _

theorem Script.extend (a : Script K H (n+1) f) (e : Follows K H (f n) p) :
    Script K H (n+1+1) (write f (n+1) p) := by
  have root : write f (n+1) p 0=f 0 := write_prev _ _ _ (by omega)
  constructor
  · constructor
    · intro j l
      by_cases eq : j=n+1
      · rw [eq,write_head]
        exact e.legal
      rw [write_prev _ _ _ (by omega)]
      exact a.legal _ (by omega)
    intro j l
    rw [write_prev _ _ _ (by omega)]
    by_cases eq : j=n
    · rw [eq,write_head]
      exact e.next
    rw [write_prev _ _ _ (by omega)]
    exact a.next _ (by omega)
  · unfold Root
    rw [root]
    exact a.root
  · rw [root]; exact a.child
  · rw [root]; exact a.zero
  · intro j l
    by_cases eq : j=n+1
    · rw [eq,write_head]
      exact e.normal
    rw [write_prev _ _ _ (by omega)]
    exact a.normal _ (by omega)
  intro j l
  rw [write_prev _ _ _ (i:=j) (by omega)]
  by_cases eq : j=n
  · rw [eq,write_head]
    exact e.memory
  rw [write_prev _ _ _ (by omega)]
  exact a.memory _ (by omega)

def settle (f : Log) (n b : ℕ) := write f n {(f n) with b:=b}

theorem same_settle (f : Log) (n b : ℕ) : Same f (settle f n b) n :=
  fun _ l => (write_prev _ _ _ l).symm

theorem set_at (f : Log) (n b : ℕ) : settle f n b n = {(f n) with b:=b} := write_head _ _ _

theorem set_bare (f : Log) (n b : ℕ) (l : i≤n) :
    (f i).bare=(settle f n b i).bare := by
  rcases Nat.eq_or_lt_of_le l with eq|lt
  · subst i; rw [set_at]; rfl
  rw [← same_settle _ _ _ _ lt]

theorem Script.settle (a : Script K H (n+1) f) (lo : (f n).g≤b) (hi : b≤H) :
    Script K H (n+1) (Timeline.settle f n b) := by
  let g := Timeline.settle f n b
  have e (i : ℕ) (l : i≤n) : (f i).bare=(g i).bare := set_bare _ _ _ l
  have h := a.legal n (by omega)
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro j l
    by_cases eq : j=n
    · rw [eq,set_at]
      exact ⟨h.level,h.first,lo,hi,h.kind,h.child⟩
    rw [← same_settle _ _ _ _ (by omega)]
    exact a.legal _ l
  · intro j l
    rw [← same_settle _ _ _ _ (by omega)]
    have s : Next K (f j) (g (j+1)).bare := by
      rw [← e _ (by omega)]
      exact ⟨(a.next _ l).rule,(a.next _ l).above⟩
    exact ⟨s.rule,s.above⟩
  · have r : (g 0).bare.d=H ∧ (g 0).bare.op=0 := by rw [← e _ (by omega)]; exact a.root
    exact r
  · have r : (g 0).bare.a=0 := by rw [← e _ (by omega)]; exact a.child
    exact r
  · have r : (g 0).bare.r=0 := by rw [← e _ (by omega)]; exact a.zero
    exact r
  · intro j l
    have r : (g j).bare.normal H := by rw [← e _ (by omega)]; exact a.normal _ l
    exact r
  intro j l
  have r : (g (j+1)).bare.op≠2 → (g (j+1)).bare.r=
      if (g (j+1)).bare.op=3 then (g j).bare.r else 0 := by
    rw [← e _ (by omega),← e _ (by omega)]
    exact a.memory _ l
  exact r

def first (H : ℕ) : Log := fun _ => ⟨H,0,0,H,H,fun _ => 0⟩

theorem Tree.begin (a : Tree K H) : Script K H 1 (first H) where
  legal _ _ := ⟨a.positive,le_rfl,le_rfl,le_rfl,by exact (by decide : 0≤3),a.live H a.positive le_rfl⟩
  next _ l := by omega
  root := ⟨rfl,rfl⟩
  child := rfl
  zero := rfl
  normal _ _ _ _ := rfl
  memory _ l := by omega

structure Oracle (K : Arity) (H : ℕ) (Q : ℕ → Log → Prop) : Prop where
  init : Q 0 (first H)
  change : ∀ n f g, Same f g n → Q n f → Q n g
  progress : ∀ n f, Script K H (n+1) f → Q n f →
    ∃ b, (f n).g≤b ∧ b≤H ∧ Q (n+1) (settle f n b)

theorem traverse (tree : Tree K H) {Q : ℕ → Log → Prop} (u : Oracle K H Q) :
    ∃ n f, Script K H (n+1) f ∧ Final K H (f n) ∧ Q (n+1) f := by
  by_contra error
  have extend : ∀ m, ∃ f, Script K H (m+1) f ∧ Q m f := by
    intro m
    induction m with
    | zero => exact ⟨_,tree.begin,u.init⟩
    | succ n ih =>
      obtain ⟨f,a,old⟩ := ih
      obtain ⟨b,l,h,r⟩ := u.progress _ _ a old
      have s := a.settle l h
      have notLast : ¬ Final K H (settle f n b n) := fun z => error ⟨_,_,s,z,r⟩
      obtain ⟨p,next⟩ := next_exists tree (s.proper (Nat.lt_succ_self n)) notLast
      exact ⟨_,s.extend next,u.change _ _ _ (fun _ lt => (write_prev _ _ _ lt).symm) r⟩
  obtain ⟨_,a,_⟩ := extend (capacity K H)
  exact Nat.not_succ_le_self _ a.bound

end
end Barrier.Timeline

