import Radius.Minor
import Radius.Forecast
import Round4.MeetingWindows

variable [Wave.Plan]

namespace Radius
open Finset Round4 Round4.Catalogue Round4.AffineBlocks Round4.GuardPatterns Round4.GuardSampling
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r m : ℕ} [NeZero M] [NeZero r] {x : Fin (d+3) ≃ Option K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

noncomputable def alarms (r : ℕ) (q : Shape (d+1) M) (t : ZMod M) (base : ZMod r)
    (role : Neighbour x a → Option ℕ) (slot : Fin (d+2) → ℕ)
    (w : Guards x a ↪ Sites M) (b : Neighbour x a) :=
  univ.filter (fun c => ∃ l, rankGate r q t (privateGuards b) w c (slotFor slot base (role b) l))

set_option exponentiation.threshold 100000 in
theorem one_line_budget (x : Fin (d+3) ≃ Option K) (a : Line K) (q : Shape (d+1) M)
    (dr : d+3=r) (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (short : M≤2*m)
    (role : Neighbour x a → Option ℕ) (slot : Fin (d+2) → ℕ) :
    let Ω := Guards x a ↪ Sites M
    let bad := (univ : Finset Ω).filter fun w => ∃ b : Neighbour x a, ∃ t z,
      Wave.depth^2 < (alarms r q t z role slot w b).card
    m^Wave.few*bad.card ≤ 2*r*(r*Fintype.card K)*(16*r^2*Wave.reach*(32*Wave.U*r))^Wave.depth*Fintype.card Ω := by
  classical
  intro Ω bad
  let I := Neighbour x a × ZMod M × ZMod r
  let E (p : I) := (univ : Finset Ω).filter fun w =>
    Wave.depth^2 < (alarms r q p.2.1 p.2.2 role slot w p.1).card
  have cover : bad ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨b,t,z,hit⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨(b,t,z),mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  let Z := (16*r^2*Wave.reach*(32*Wave.U*r))^Wave.depth
  have each (p : I) : m^Wave.depth*(E p).card ≤ Z*Fintype.card Ω :=
    minor_loss q p.2.1 (privateGuards p.1) st mp dr le_rfl (slotFor slot p.2.2 (role p.1))
  have sum : m^Wave.depth*bad.card ≤ Fintype.card I*(Z*Fintype.card Ω) := by
    calc
      _ ≤ m^Wave.depth*(∑ p, (E p).card) := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ ≤ ∑ _p : I, Z*Fintype.card Ω := by rw [mul_sum]; exact sum_le_sum (fun i _ => each i)
      _ = _ := by simp
  have idx : Fintype.card I ≤ (r*Fintype.card K)*(2*m*r) := by
    simp only [I,Fintype.card_prod,ZMod.card]
    have c := (neighbour_count x a).trans (Nat.mul_le_mul_right _ dr.le)
    exact Nat.mul_le_mul c (Nat.mul_le_mul_right _ short)
  apply Nat.le_of_mul_le_mul_left _ mp
  calc
    _ = m^Wave.depth*bad.card := by rw [← mul_assoc,← pow_succ']
    _ ≤ _ := sum.trans (Nat.mul_le_mul_right _ idx)
    _ = _ := by change (r*Fintype.card K)*(2*m*r)*(Z*Fintype.card Ω)=m*(2*r*(r*Fintype.card K)*Z*Fintype.card Ω); ring

end Radius
