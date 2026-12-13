import Triad.Traverse

/-! Reading barriers on fixed stationary data. This scan does not make
any moves, so it is available before choosing the additive constants. -/
namespace Barrier.Timeline
noncomputable section
open Job
variable {K : Arity} {H n i j : ℕ} {f g : Log} {score : Box → ℕ}

def Settled (score : Box → ℕ) (p : Job) :=
  6≤score (p.box p.b) ∧ ∀ h, p.g≤h → h<p.b → score (p.box h)<6

def Frozen (score : Box → ℕ) (n : ℕ) (f : Log) := ∀ i, i<n → Settled score (f i)

def AllTop (K : Arity) (H : ℕ) (z : Box) := ∃ p, Proper K H p ∧ z=p.box H

def ReadyAt (K : Arity) (H r : ℕ) (score : Box → ℕ) :=
  ∀ z, AllTop K H z → r ≤ score z

theorem Frozen.cut {W C A : Type*} {D : Device W C A} {x : W}
    (h : Frozen (D.grade x) n f) (H : ℕ) : (D.layout H f).Cut n x := h

theorem Frozen.take (h : Frozen score n f) (l : i≤n) : Frozen score i f :=
  fun _ u => h _ (by omega)

theorem frozen_oracle (ready : ReadyAt K H 6 score) : Oracle K H (Frozen score) := by
  refine ⟨fun i l => by omega,?_,?_⟩
  · intro n f g same h i lt
    rw [← same _ lt]
    exact h _ lt
  intro n f a h
  have b := a.proper (Nat.lt_succ_self n)
  have top := ready _ ⟨_,b,rfl⟩
  let y := fun t => score ((f n).box t)
  let endAt := barrier y (f n).g H
  have hi := Nat.le_trans b.legal.last b.legal.high
  have hit : 6 ≤ y endAt := hit_at hi top
  refine ⟨endAt,(seek_spec _ _ _).1,seek_bound hi _,?_⟩
  intro i l
  by_cases eq : i=n
  · rw [eq,set_at]
    refine ⟨hit,?_⟩
    intro k lo lt
    by_contra! success
    have : endAt≤k := seek_le lo (Or.inl success)
    exact lt.not_ge this
  rw [← same_settle _ _ _ _ (by omega)]
  exact h _ (by omega)

theorem scan_exists (tree : Tree K H) (ready : ReadyAt K H 6 score) :
    ∃ n f, Script K H (n+1) f ∧ Final K H (f n) ∧ Frozen score (n+1) f :=
  traverse tree (frozen_oracle ready)

def Matches (p : Job) (leaf : ℕ → ℕ) (j : ℕ) := ∀ i, j < i → p.addr i=leaf i

structure Leaf (K : Arity) (H : ℕ) (leaf : ℕ → ℕ) : Prop where
  bounded : ∀ i, 1≤ i → i≤H → leaf i<K i
  outside : ∀ i, i=0 ∨ H < i → leaf i=0

/-- Covers the four home jobs of every child and the higher boxes
for all proper jobs below the same node. -/
def GoodNode (K : Arity) (H : ℕ) (score : Box → ℕ) (leaf : ℕ → ℕ) (j : ℕ) :=
  ∀ p, Proper K H p → p.d≤j → Matches p leaf j → 6 ≤ score (p.box j)

def GoodLeaf (K : Arity) (H : ℕ) (score : Box → ℕ) (leaf : ℕ → ℕ) :=
  Leaf K H leaf ∧ ∀ i, 1≤ i → i≤H → GoodNode K H score leaf i

variable {leaf : ℕ → ℕ}

theorem Frozen.ceiling (scan : Frozen score n f) (a : Script K H n f)
    (good : GoodNode K H score leaf j) (l : i<n) (low : (f i).d≤j)
    (path : Matches (f i) leaf j) : (f i).g≤j ∧ (f i).b≤j := by
  suffices (f i).g≤j by
    refine ⟨this,le_of_not_gt (fun lt => ?_)⟩
    exact ((scan _ l).2 j this lt).not_ge (good _ (a.proper l) low path)
  induction i with
  | zero =>
    have := a.root.1
    have := (a.legal _ l).last
    have := (a.legal _ l).high
    omega
  | succ i ih =>
    have step := a.next _ l
    have r := step.rule
    unfold Rule at r
    by_cases b : (f i).d≤j
    · have pa : Matches (f i) leaf j :=
        fun k h => (step.above _ (Or.inl (by omega))).trans (path _ h)
      have st := ih (by omega) b pa
      have bound : (f i).b ≤ j := by
        by_contra! lt
        exact ((scan i (by omega)).2 _ st lt).not_ge (good _ (a.proper (by omega)) b pa)
      omega
    omega

theorem Frozen.home (scan : Frozen score n f) (a : Script K H n f)
    (good : GoodNode K H score leaf j) (l : i<n) (same : (f i).d=j)
    (path : Matches (f i) leaf j) : (f i).b=(f i).d := by
  have := (scan.ceiling a good l same.le path).2
  have := (a.legal _ l).first
  have := (a.legal _ l).last
  omega

end
end Barrier.Timeline

