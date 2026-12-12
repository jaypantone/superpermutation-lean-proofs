import Sweep.Supply
import Radius.Forecast
import Sweep.Constants
import Quantitative.StageSourceCertificate
import Round4.AffineBlocks

variable [Wave.Plan]
namespace Sweep
set_option exponentiation.threshold 20000

abbrev net := Wave.depth-12

/-- One radix factor of the palette gain pays for the spacing of
the retained offsets. The remainder is reused at every step. -/
structure Parameters (r D A : ℕ) : Prop where
  large : floorRoles ≤ r
  width : D+1=r
  fieldSize : D=Wave.baseline
  basis : ∃ b : ℕ, 4096 ≤ b ∧ r ≤ b^Wave.dims ∧ Suitable b r ∧ A=b^net
  minA : 9 ≤ A
  maxA : A ≤ r
  power : 2^(Wave.units-13*Wave.depth) ≤ A

theorem Growth.lower {r n : ℕ} (s : Growth r n) : scale*r^3≤n := by
  rw [show r^3=r^2*r by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Round4.Catalogue.radial_ge _))).trans s.base

theorem scale_lb : 2^385≤scale := by
  have u : 2^385≤Wave.U := Nat.pow_le_pow_right (by decide) ((by decide : 385≤4096).trans Wave.big)
  exact u.trans ((show Wave.U≤budget by simpa only [pow_one] using Nat.pow_le_pow_right Wave.up (show 1≤12 by decide)).trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)))

theorem Growth.fixed {r n : ℕ} (s : Growth r n) : 2^385*r^3≤n :=
  (Nat.mul_le_mul_right _ scale_lb).trans s.lower

theorem cover_period (b : ℕ) (hb : Wave.side=b) : Radius.period*b^net ≤ 2*b^Wave.save := by
  have e : Wave.save=net+1 := by have := Wave.long; dsimp [Wave.save,net]; omega
  have p : Radius.period≤2*b := by
    rw [←hb,Wave.side_eq]
    have := Wave.up
    dsimp only [Radius.period]; omega
  exact (Nat.mul_le_mul_right _ p).trans_eq (by rw [e,pow_succ]; ring)

namespace Parameters
variable {r D A : ℕ}

theorem hr (p : Parameters r D A) : 4096≤r := (by decide : 4096≤2^128).trans (Wave.giant p.large)

theorem two (p : Parameters r D A) : 2≤D := by have := p.hr; have := p.width; omega

theorem narrow (p : Parameters r D A) : D≤r := p.width ▸ Nat.le_succ D

theorem exp {s : ℕ} (p : Parameters r (2^s) A) : s=Wave.units := by
  have h := p.fieldSize
  exact (Nat.pow_right_injective (by decide : 2≤2)) h

theorem choose (large : floorRoles ≤ r) (width : D+1=r) (fd : D=Wave.baseline) :
    ∃ A : ℕ, Parameters r D A := by
  have big : 4096≤Wave.side := by have := Wave.dside; have := Wave.long; unfold Wave.dims at *; omega
  have sp : 0<Wave.side := by omega
  have lo : r ≤ Wave.side^Wave.dims := by rw [←width,fd]; exact Wave.base_cover
  have hi : Suitable Wave.side r := ⟨rfl, by rw [Wave.base_eq,←width,fd]; omega⟩
  refine ⟨Wave.side^net,large,width,fd,⟨Wave.side,big,lo,hi,rfl⟩,?_,?_,?_⟩
  · have en : 1≤net := by have := Wave.long; unfold net; omega
    exact (show 9≤Wave.side by omega).trans (by simpa only [pow_one] using Nat.pow_le_pow_right sp en)
  · exact (Nat.pow_le_pow_right sp (by unfold net; omega)).trans hi.2
  · unfold Wave.side
    rw [←pow_mul 2 Wave.depth net]
    apply Nat.pow_le_pow_right (by decide)
    have h : 13+net=Wave.depth+1 := by unfold net; have := Wave.long; omega
    have t := congrArg (fun x => Wave.depth*x) h
    rw [Nat.mul_add,Nat.mul_comm Wave.depth 13] at t
    unfold Wave.units; omega

end Parameters
end Sweep
