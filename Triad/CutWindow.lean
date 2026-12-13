import Triad.Alternatives

/-! The split between the rolling segment and the initial two jobs
can be read directly from the preceding list of barriers. -/
namespace Barrier.Timeline
open Job
open scoped Classical

variable {K : Arity} {H n i j k : ℕ} {f : ℕ → Job} {p q r : Job}

/-- Even at a return, having the same level as the true successor
already determines all the boxes. It need not determine the start. -/
theorem Possible.boxes (act : Next K p q) (alt : Possible K p r)
    (eq : q.d = r.d) : q.box = r.box := by
  obtain ⟨ea,eo⟩ := alt.same act eq
  obtain ⟨b,u⟩ := alt
  have e (i : ℕ) (hi : r.d ≤ i) : q.addr i = r.addr i := by
    rcases Nat.eq_or_lt_of_le hi with a|a
    · subst i
      unfold Job.a at ea
      rwa [eq] at ea
    exact (act.above i (Or.inr (by omega))).symm.trans (u.above i (Or.inr a))
  have term : (if r.op=2 then q.r else 0) = (if r.op=2 then r.r else 0) := by
    have v := act.rule
    have w := u.rule
    have fix : Job.a {p with b:=b} = p.a := rfl
    simp only [Rule,fix] at v w
    split <;> omega
  funext h
  have addr : (fun i => if h ≤ i ∧ r.d ≤ i then q.addr i else 0) =
      (fun i => if h ≤ i ∧ r.d ≤ i then r.addr i else 0) := by
    funext i
    split
    · next a => exact e i a.2
    · rfl
  simp only [Job.box,eq,ea,eo,addr,term]

theorem Possible.disjoint (alt : Possible K p r) (h t : ℕ) :
    p.box h ≠ r.box t := by
  obtain ⟨b,u⟩ := alt
  intro bad
  have : p.op=r.op := congrArg Box.kind bad
  have v := u.rule
  simp only [Job.Rule] at v
  omega

noncomputable def restart (f : ℕ → Job) : ℕ → ℕ
  | 0 => 0
  | j+1 => if (f j).Reset then j+1 else restart f j

def Root (H : ℕ) (f : ℕ → Job) := (f 0).d=H ∧ (f 0).op=0

theorem Walk.after_reset (a : Walk K H n f) (root : Root H f)
    (jn : j < n) : Window K H n f (restart f j) j := by
  induction j with
  | zero => exact ⟨⟨a,Nat.le_refl _,jn,fun k x y => by omega⟩,Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨s,t⟩ := ih (by omega)
    rw [restart]
    split
    · next h =>
        exact ⟨⟨a,Nat.le_refl _,jn,fun k x y => by omega⟩,Or.inr (a.seed root.2 (by omega) h)⟩
    · next h =>
        refine ⟨⟨a,Nat.le_succ_of_le s.lo,jn,?_⟩,t⟩
        intro k ik kj
        by_cases eq : k=j
        · rwa [eq]
        exact s.clear k ik (by omega)

theorem Window.seeds (a : Window K H n f i j) (root : Root H f)
    (two : 2 ≤ j) : Seed f i := by
  rcases a.initial with e|h
  · subst i
    have := a.hi
    have r := (a.walk.next 0 (by omega)).rule
    have l := a.walk.legal 1 (by omega)
    have := l.first
    have := l.last
    have := l.high
    have u := root.1
    have v := root.2
    simp only [Rule,Nat.zero_add] at r
    exact (a.clear 1 (by omega) (by omega) ⟨by omega,by omega⟩).elim
  exact h

theorem Window.low (a : Window K H n f i j)
    (ik : i ≤ k+2) (kj : k < j) (h : ℕ) (g : (f k).g ≤ h) (b : h < (f k).b) :
    h < (f j).g := by
  by_cases ge : i ≤ k
  · have := (a.part ge (Nat.le_of_lt kj) (Nat.le_refl _)).barrier_le kj
    omega
  rcases a.initial with e|s
  · omega
  have := s.two
  rcases show k=i-2 ∨ k=i-1 by omega with e|e
  · rw [e] at g b
    have := s.homeD
    omega
  rw [e] at g b
  have := s.homeC
  have := s.reset.2
  omega

end Barrier.Timeline

