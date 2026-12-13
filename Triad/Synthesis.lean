import Triad.Layout

/-! Surjectivity at a cut and the one-unit root margin. This combines
first-success matching, a fixed schedule of barriers, and the recovery
of virtual fields. The only command hypothesis is agreement of the
inputs read by replay, not equality of requests or preimage existence. -/
namespace Barrier
noncomputable section
universe u v w b

structure Controller {W : Type u} {C : Type w} {B : Type b}
    (L : Layout W C B) (I : Type v) where
  key : ℕ → I
  signal : ℕ → W → Message
  pre : ℕ → W → (I → Message) → Query C
  post : ℕ → W → (I → Message) → Query C

namespace Controller
variable {W : Type u} {I : Type v} {C : Type w} {B : Type b}
variable {L : Layout W C B} (P : Controller L I)

def toProgram : Program W I C where
  key := P.key
  signal := P.signal
  cut := L.Cut
  move := L.Fire
  before := P.pre
  after := P.post

def Stable (q : ℕ) :=
  ∀ c k x y R, L.Cut q x → L.Cut (q+1) y → L.At q c k x y →
    Query.Same (P.pre q x R) (P.post q y R)

abbrev Reaches := P.toProgram.Path

variable {P} {n q : ℕ} {x y : Virtual W I}

theorem locally (a : L.Good q) (prev : ∀ p, p < q → L.Good p)
    (r : P.Stable q) : P.toProgram.Local q where
  next _ _ _ _ := a.single_output
  prev _ _ _ _ := a.single_input
  onto c _ v := a.undo prev c v
  stable c x y R v t f := by
    obtain ⟨k,e⟩ := f
    exact r c k x y R v t e

theorem step_site (a : L.Good q) (h : P.toProgram.Step q x y) :
    ∃ k c, L.start q ≤ k ∧ k ≤ L.bound q ∧ L.edge q c k x.raw y.raw := by
  obtain ⟨k,u⟩ := h.2.2.2
  exact ⟨k,_,u.lo,u.le_bound a h.2.1,u.chosen⟩

theorem untouched (h : P.Reaches n x y)
    (good : ∀ q, q < n → L.Good q) {z : B}
    (free : ∀ q, q < n → ∀ k, L.start q ≤ k → k ≤ L.bound q → L.cell q k ≠ z) :
    L.grade x.raw z = L.grade y.raw z := by
  induction n generalizing y with
  | zero => rw [h.2]
  | succ n ih =>
    obtain ⟨u,w,f⟩ := h
    have a := good n (by omega)
    obtain ⟨k,c,lo,hi,e⟩ := step_site a f
    exact (ih w (fun q l => good q (by omega)) (fun q l => free q (by omega))).trans
      (a.off c k _ _ e _ (free n (by omega) k lo hi).symm)

theorem margin (h : P.Reaches n x y) (good : ∀ q, q < n → L.Good q) (z : B) :
    L.grade y.raw z ≤ L.grade x.raw z + 1 := by
  induction n generalizing y with
  | zero => rw [h.2]; omega
  | succ n ih =>
    obtain ⟨u,w,f⟩ := h
    have a := good n (by omega)
    have g : ∀ q, q < n → L.Good q := fun q l => good q (by omega)
    obtain ⟨k,c,lo,hi,e⟩ := step_site a f
    by_cases eq : z = L.cell n k
    · subst z
      have prev := untouched w g (z:=L.cell n k)
        (fun p lp i pi ib => a.fresh p lp i pi ib k lo (le_trans hi a.hi))
      rw [prev]
      exact a.edit c k _ _ e
    rw [← a.off c k _ _ e z eq]
    exact ih w g

/-- Every virtual target with the prescribed barriers and grades ≥9 at
the top has a unique initial state with grades ≥8 at the top. -/
theorem reach_cut (P : Controller L I) (n : ℕ) (top : B → Prop)
    (good : ∀ q, q < n → L.Good q) (stable : ∀ q, q < n → P.Stable q)
    (y : Virtual W I) (valid : L.Cut n y.raw) (cap : ∀ z, top z → 9 ≤ L.grade y.raw z) :
    ∃! x, P.Reaches n x y ∧ (∀ z, top z → 8 ≤ L.grade x.raw z) := by
  have loc (q : ℕ) (l : q < n) : P.toProgram.Local q :=
    locally (good q l) (fun i il => good i (by omega)) (stable q l)
  obtain ⟨x,h,u⟩ := P.toProgram.backwards n loc y valid
  refine ⟨x,⟨h,?_⟩,fun a m => u a m.1⟩
  intro z hz
  have e := margin (P:=P) h good z
  have := cap z hz
  omega

end Controller
end
end Barrier
