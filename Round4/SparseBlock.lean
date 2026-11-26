import Round4.ContourInventory
import Quantitative.StageSourceCertificate

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.PeriodicRepair CoefficientTwoPrecision Finset
open StageState SourceUniverse SourceFamilyAdapter SourceAdvancement StageSourceCertificate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {r n R m : Nat}

/-- Equation (8) for an actual ordinary-word width block on any admissible
affine grid, above every built stage of the indicated size. -/
theorem sparse_block (S : BuiltStage m) (x : Fin (r-3+3) ↪ K) (hr : 4096≤r) (rR : r≤R) (Rmin : 18377≤R)
    (odd : Odd r) (period : 391∣r) (size : Round4.Rate.scale^2*R^13≤n^2)
    (remain : n*(R-1)≤m*R) (width : Fintype.card K≤12*2^20*R^2) (two : 2≤Fintype.card K)
    (pad : Nat.ModEq (r*(r-2)) (m+(r*Fintype.card K-r)) r) :
    ∃ B : Block S (r*Fintype.card K),
      (Fintype.card K)^2*risingCount m (r*Fintype.card K)≤2^20*m*B.sourceRows ∧
      (m:ℚ)*(B.sourceCharge+B.advancedCircles:Nat)≤(2+2.1/(r:ℚ))*B.sourceRows ∧
      m*B.advancedCircles≤r*B.sourceCharge := by
  classical
  let d := r-3
  let D := Fintype.card K
  let W := r*D
  let G := W-r
  let M := m+G
  let h := ⌈(M:ℝ)*Real.log (3*(r:ℝ))/d⌉₊
  have rk : d+3=r := by dsimp [d]; omega
  have depth : 1000000000000*R^6≤m := catalogue_stage_size (by omega) le_rfl size remain le_rfl
  have grow := Nat.pow_le_pow_right (by omega : 0<R) (by decide : 3≤6)
  have cap : G≤12582912*R^3 := (Nat.sub_le ..).trans ((Nat.mul_le_mul rR width).trans_eq (by ring))
  have overhead : 99*M≤100*m := by dsimp only [M]; omega
  have sq := (Nat.pow_le_pow_left rR 2).trans (Nat.pow_le_pow_right (by omega : 0<R) (by decide : 2≤6))
  have one := Nat.one_le_pow 6 R (by omega)
  have mp : 0<m := by omega
  have rp : 0<r := by omega
  have dp : 0<D := by change 0<Fintype.card K; omega
  have wp : 0<W := Nat.mul_pos rp dp
  have rwid : r≤W := Nat.le_mul_of_pos_right r dp
  have WG : G+r=W := Nat.sub_add_cancel rwid
  have mM : m≤M := Nat.le_add_right .. 
  letI : NeZero m := ⟨Nat.ne_of_gt mp⟩
  letI : NeZero M := ⟨Nat.ne_of_gt (mp.trans_le mM)⟩
  have deep : 1000000000000*r^6≤M := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rR 6)).trans (depth.trans mM)
  have sc : SampleScale r M d h (M-h) := sample_scale r M hr (by omega)
  have counts (a : Line K) : Fintype.card (Guards x a)=G := (total_guards x a).trans (by rw [rk])
  obtain ⟨wlen,nd,sat,ten,nextFresh,nextNine⟩ := alphabet_data S W wp
  have oldPos : 0<S.A0.length := by rwa [S.size]
  obtain ⟨A⟩ := stage_alphabet (x := x) (M := M) (controls S W) S.A0 S.size nd (wlen.trans (by rw [rk]))
    (fun a => by rw [counts])
  obtain ⟨stock,cats,valid,supply,sub,compat,marg,avg⟩ := section_one_catalogue r M hr deep odd pad
  obtain ⟨draw,E,sign,number⟩ := contour_index_supply (x := x) A.embed sc (rfl : M=m+G) counts rR Rmin size remain
    width two period stock cats (fun q mem => (valid q mem).1) supply sub marg avg
  have aligned : r∣M := Nat.modEq_zero_iff_dvd.mp ((pad.of_dvd (Nat.dvd_mul_right ..)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)))
  obtain ⟨L,ins,dis,floor,charge,ports⟩ := contour_inventory (cats := fun a => cats (draw a)) A
    (fun a q mem => valid q (sub _ mem)) (fun a => compat (draw a)) sign rk hr odd period aligned deep oldPos nd sat
  have hsize : (controls S W++S.A0).length=(M+(d+2)-1)+2 := by rw [List.length_append,wlen,S.size]; dsimp only [M]; omega
  have three : 3≤(M+(d+2)-1)+2 := by omega
  have oldNine : 9∉S.A0 := fun mem => sat (List.mem_append_right _ mem)
  let B : Block S W := CanonicalSourceFamily.widthBlock _ _ (next m W) _ oldPos nd oldNine hsize three nextFresh nextNine ten L ins dis
  have exactCounts := CanonicalSourceFamily.widthBlock_counts _ _ (next m W) _ oldPos nd oldNine hsize three nextFresh nextNine ten L ins dis
  change B.sourceRows=_ ∧ B.sourceCharge=_ ∧ B.advancedCircles=_ at exactCounts
  have circlesEq := exactCounts.2.2.trans (circles_length L).symm
  have density := inventory_density hr rk (rfl : m+G=M) (by omega) overhead number floor
  rw [WG] at density
  obtain ⟨price,circle⟩ := inventory_price hr mM (by omega) floor charge ports
  exact ⟨B,exactCounts.1 ▸ density,by rw [exactCounts.1,exactCounts.2.1,circlesEq]; exact price,
    by rw [exactCounts.2.1,circlesEq]; exact circle⟩

end Round4.AffineBlocks
