import Wave.Plan
import Crest.Deviation
import Round4.SeparatedPopulation

variable [Wave.Plan]

namespace Sweep
open Round4.Catalogue
set_option exponentiation.threshold 100000

abbrev floorRoles := Wave.floor
abbrev budget := Wave.U^12
abbrev scale : ℕ := 2*budget

theorem budget_lb : 2^120 ≤ budget := by
  have a : Wave.U ≤ budget := by simpa only [pow_one] using Nat.pow_le_pow_right Wave.up (show 1≤12 by decide)
  exact (by decide : 2^120 ≤ 2^192).trans (Wave.ud.trans a)

/-- Scale needed by the many-line estimate after accounting for all
window positions. The low power is exposed for local estimates. -/
structure Growth (r n : ℕ) : Prop where
  base : scale*(r^2*radial r)≤n
  fine : scale^Wave.few*r^(3*Wave.depth+3)≤n^Wave.few
  inflate : scale*r^3*Crest.bits r ≤ n
  high : 2*n ≤ r^4

variable {n r m M D A : ℕ}

theorem ample (size : Growth r n) (remain : n≤2*m) :
    budget*(r^2*radial r)≤m ∧ (budget)^Wave.few*r^(3*Wave.depth+3)≤m^Wave.few := by
  have s := size.base.trans remain
  have t := size.fine.trans (Nat.pow_le_pow_left remain Wave.few)
  rw [show scale=2*budget by rfl,mul_pow,mul_pow 2 m,Nat.mul_assoc] at t
  rw [show scale=2*budget by rfl,Nat.mul_assoc] at s
  exact ⟨(Nat.mul_le_mul_left_iff (by decide : 0<2)).mp s,(Nat.mul_le_mul_left_iff (by positivity : 0<2^Wave.few)).mp t⟩

theorem stage_size (size : Growth r n) (remain : n ≤ 2*m) (extra : m≤M) :
    2^120*r^2*radial r ≤ M := by
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ budget_lb).trans ((ample size remain).1.trans extra)

theorem width_room (hr : 4096≤r) (size : Growth r n) (remain : n≤2*m) (narrow : D≤r) :
    2^120*r^3 ≤ m ∧ 1000*r*(4*r+2*(2^60*r)+r*D+2) ≤ m := by
  have le := radial_stage r m (stage_size size remain le_rfl)
  refine ⟨le,le_trans ?_ le⟩
  have rp : 0<r := by omega
  have a : r ≤ r^2 := by simpa using Nat.pow_le_pow_right rp (show 1≤2 by decide)
  have b : r^2 ≤ r^3 := Nat.pow_le_pow_right rp (by decide)
  have d : r*(r*D) ≤ r^3 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ narrow)).trans
      (by rw [show r*(r*r)=r^3 by ring])
  nlinarith only [a,b,d,rp]

end Sweep
