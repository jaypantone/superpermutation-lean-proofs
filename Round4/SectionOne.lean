import Round4.ShapeDiscrepancy
import Round4.Rate

namespace Round4.Catalogue
open Finset Real
attribute [local instance 10] Classical.propDecidable

/-- The size assumption used for the catalogue follows from the manuscript's
precision-indexed stage hypotheses, before any additional padding. -/
theorem catalogue_stage_size {n R r m M : Nat} (hr : 4096≤r) (rR : r≤R)
    (size : Round4.Rate.scale^2*R^13 ≤ n^2) (remain : n*(R-1) ≤ m*R) (extra : m≤M) :
    1000000000000*r^6 ≤ M := by
  have rp : 0<R := by omega
  have span : R ≤ 2*(R-1) := by omega
  have nm : n ≤ 2*m := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0<R)).mp
    calc
      n*R ≤ n*(2*(R-1)) := Nat.mul_le_mul_left _ span
      _ = 2*(n*(R-1)) := by ring
      _ ≤ 2*(m*R) := Nat.mul_le_mul_left _ remain
      _ = _ := by ring
  have base : (2*1000000000000)^2 ≤ Round4.Rate.scale^2 := by decide
  have grow : r^12 ≤ R^13 := (Nat.pow_le_pow_left rR 12).trans (Nat.pow_le_pow_right rp (by decide))
  have z : (2*(1000000000000*r^6))^2 ≤ (2*M)^2 := calc
    _ = (2*1000000000000)^2*r^12 := by ring
    _ ≤ Round4.Rate.scale^2*R^13 := Nat.mul_le_mul base grow
    _ ≤ n^2 := size
    _ ≤ (2*M)^2 := Nat.pow_le_pow_left (nm.trans (Nat.mul_le_mul_left 2 extra)) 2
  by_contra! bad
  have strict := Nat.pow_lt_pow_left (show 2*M < 2*(1000000000000*r^6) by omega) (by decide : 2≠0)
  omega

/-- The raw population and one-erasure catalogue of Section 1. The single
family consists of sorted, discrepancy-controlled shapes satisfying every
gap, separation, mesh and exceptional-index test. Its distribution is
compatible at every pair of actual sweep prefixes and translations. -/
theorem section_one_catalogue (r M : Nat) [NeZero M] (hr : 4096 ≤ r) (stage : 1000000000000*r^6 ≤ M)
    (odd : Odd r) (pad : Nat.ModEq (r*(r-2)) M r) :
    let d := r-3
    let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
    let Ω := (Fin (d+2) → Fin M) → Fin (72*(d+1+2)^2)
    ∃ (raw : Finset (Shape (d+1) M)) (cats : Ω → Finset (Shape (d+1) M)),
      (∀ q ∈ raw, RawGeometry r h q ∧ BalancedShape r q) ∧
      M^d ≤ 7*r*(d+1).factorial*raw.card ∧
      (∀ u, cats u ⊆ raw) ∧
      (∀ u, ∀ q ∈ cats u, ∀ v ∈ cats u, q≠v → ∀ dir dir' n n' a b,
        ((sweepSites q dir n a) ∩ (sweepSites v dir' n' b)).card < d+1) ∧
      (∀ q, 72*r^2 * (univ.filter (fun u => q ∈ cats u)).card ≤ Fintype.card Ω) ∧
      raw.card * Fintype.card Ω ≤ 87*r^2 * ∑ u, (cats u).card := by
  classical
  let d := r-3
  let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
  let J := M-h
  let L := 1000000*r^2
  have rp : 0<r := by omega
  have dr : d+3=r := by dsimp [d]; omega
  have eqr : d+1+2=r := by omega
  have sub : d+1=r-2 := by omega
  have powers (a : Nat) (ha : a≤6) : r^a ≤ r^6 := Nat.pow_le_pow_right rp ha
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
  have small := counted_raw scale div stage unit mass (DrawDiscrepancy J r) (BalancedShape r)
    (loss.trans (by linarith [show 0≤(J:ℝ)^d by positivity])) (fun _ _ _ dw _ g spelled test =>
      balanced_after_sort scale dw g.coding.gaps.anchor spelled test)
  let raw := univ.filter (fun q : Shape (d+1) M => RawGeometry r h q ∧ BalancedShape r q)
  have valid (q) (m : q∈raw) : RawGeometry r h q ∧ BalancedShape r q := (mem_filter.mp m).2
  have hlt : 0<h-1 := by have := sample_height_large scale; omega
  have long : (d+1+1)*L < M := by
    have p : (d+1+1)*L ≤ r*L := Nat.mul_le_mul_right _ (by omega)
    have eq : r*L=1000000*r^3 := by dsimp [L]; ring
    omega
  have room : 2*L+4 ≤ M := by dsimp [L]; omega
  obtain ⟨cats,subset,compat,marg,avg⟩ := physical_catalogue (L := L) raw
    (fun q hq => (valid q hq).1.coding) (by omega) hlt (by dsimp [L]; positivity) long room odd' pad'
  refine ⟨raw,cats,valid,small,subset,compat,?_,?_⟩
  · intro q
    exact (Nat.mul_le_mul_right _ (show 72*r^2 ≤ 72*(d+1+2)^2 by rw [eqr])).trans (marg q)
  · exact avg.trans (Nat.mul_le_mul_right _ (show 87*(d+1+2)^2 ≤ 87*r^2 by rw [eqr]))

end Round4.Catalogue
