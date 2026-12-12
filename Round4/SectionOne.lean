import Radius.Seeds
import Round4.Rate

namespace Round4.Catalogue
open Finset Real
attribute [local instance 10] Classical.propDecidable

/-- Population with short sums made by expanding the zero-sum family. -/
theorem section_one_catalogue (r M : Nat) [NeZero M] (hr : 4096 ≤ r) (stage : 2^120*r^2*radial r ≤ M)
    (odd : Odd r) (pad : Nat.ModEq (r*(r-2)) M r) :
    let d := r-3
    let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
    ∃ raw : Finset (Shape (d+1) M),
      (∀ q ∈ raw, RawGeometry r h q ∧ BalancedShape r q) ∧
      M^d ≤ 112*(d+1).factorial*raw.card := by
  classical
  let d := r-3
  let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
  let J := M-h
  let L := 1000000*r
  have rp : 0<r := by omega
  have dr : d+3=r := by dsimp [d]; omega
  have eqr : d+1+2=r := by omega
  have sub : d+1=r-2 := by omega
  have level := radial_stage _ _ stage
  have powers (a : Nat) (ha : a≤3) : r^a ≤ r^3 := Nat.pow_le_pow_right rp ha
  have sq := powers 2 (by decide); have cube := powers 3 (by decide)
  have one := powers 1 (by decide); rw [pow_one] at one
  have scale : SampleScale r M d h J := sample_scale r M hr (by omega)
  have mass := truncation_mass r M hr (by omega)
  have odd' : Odd (d+1) := by obtain ⟨k,hk⟩ := odd; exact ⟨k-1,by omega⟩
  have pad' : Nat.ModEq ((d+1+2)*(d+1)) M (d+1+2) := by rw [eqr,sub]; exact pad
  have unit := degree_unit_of_padding (M := M) odd' pad'
  have div : r ∣ M := Nat.modEq_zero_iff_dvd.mp ((pad.of_dvd (Nat.dvd_mul_right ..)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)))
  have hJ : J≤M := Nat.sub_le ..
  have dR : d≤r := by omega
  have loss := draw_discrepancy_loss (M := M) J r scale.J_pos hJ rp dR
  have small := counted_raw scale div stage unit mass (DrawDiscrepancy J r) (SeedBalance r)
    (loss.trans (by linarith [show 0≤(J:ℝ)^d by positivity])) (fun _ _ _ dw _ g spelled test =>
      balanced_after_sort scale dw g.anchor spelled test)
  let raw := univ.filter (fun q : Shape (d+1) M => SeedGeometry r h q ∧ SeedBalance r q)
  have valid (q) (m : q∈raw) : SeedGeometry r h q ∧ SeedBalance r q := (mem_filter.mp m).2
  exact Radius.expanded dr hr raw valid small

end Round4.Catalogue
