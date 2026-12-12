import Round4.ContourInventory
import Sweep.Density
import Sweep.Contours
import Sweep.Parameters
import Quantitative.StageSourceCertificate

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.SparseBlock. -/
namespace Sweep
set_option exponentiation.threshold 5000
open Round4 Round4.AffineBlocks
open Round4.Catalogue Round4.PeriodicRepair CoefficientTwoPrecision Finset
open StageState SourceUniverse SourceFamilyAdapter SourceAdvancement StageSourceCertificate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {gain r n R m : Nat}

/-- Equation (8) for an actual ordinary-word width block on any admissible
affine grid, above every built stage of the indicated size. -/
private theorem pay {b D P r M d c : ℕ} (hb : Wave.side=b)
    (num : b^Wave.save*D*P*(r-1)*M^d≤(224*2^1105*2*Radius.period)*r^2*c) :
    b^net*D*P*(r-1)*M^d≤(224*2^1105*2*2)*r^2*c := by
  have pp : 0<Radius.period := by unfold Radius.period; omega
  apply (Nat.mul_le_mul_left_iff pp).mp
  calc
    _ = (Radius.period*b^net)*D*P*(r-1)*M^d := by ring
    _ ≤ (2*b^Wave.save)*D*P*(r-1)*M^d := by have := cover_period b hb; gcongr
    _ = 2*(b^Wave.save*D*P*(r-1)*M^d) := by ring
    _ ≤ 2*((224*2^1105*2*Radius.period)*r^2*c) := Nat.mul_le_mul_left _ num
    _ = _ := by ring

theorem block_supply (S : BuiltStage m) (x : Fin (r-3+3) ≃ Option K) (pars : Parameters r (Fintype.card K) gain)
    (odd : Odd r) (period : Radius.period∣r) (res : r%3=2) (size : Growth r n)
    (remain : n≤2*m) (sm : m≤n)
    (pad : Nat.ModEq (r*(r-2)) (m+(r*Fintype.card K-r)) r) :
    ∃ B : Block S (r*Fintype.card K),
      gain*(Fintype.card K)^2*risingCount m (r*Fintype.card K)≤2^1180*m*B.sourceRows ∧
      (m:ℚ)*(B.sourceCharge+B.advancedCircles:Nat)≤(2+2.1/(r:ℚ))*B.sourceRows ∧
      m*B.advancedCircles≤r*B.sourceCharge := by
  classical
  have hr := pars.hr
  have width := pars.narrow
  have two := pars.two
  let d := r-3
  let D := Fintype.card K
  let W := r*D
  let G := W-r
  let M := m+G
  let h := ⌈(M:ℝ)*Real.log (3*(r:ℝ))/d⌉₊
  have rk : d+3=r := by dsimp [d]; omega
  have ev : Even (d+2) := by clear period; obtain ⟨k,hk⟩ := odd; exact ⟨k,by omega⟩
  have depth : 2^120*r^3≤m := radial_stage _ _ (stage_size size remain le_rfl)
  have cap : G≤r^2 := (Nat.sub_le ..).trans ((Nat.mul_le_mul_left r width).trans_eq (sq r).symm)
  have sqr := Nat.pow_le_pow_right (by omega : 0<r) (by decide : 2≤3)
  have overhead : 99*M≤100*m := by dsimp only [M]; omega
  have one := Nat.one_le_pow 3 r (by omega)
  have mp : 0<m := by omega
  have rp : 0<r := by omega
  have dp : 0<D := by change 0<Fintype.card K; omega
  have wp : 0<W := Nat.mul_pos rp dp
  have rwid : r≤W := Nat.le_mul_of_pos_right r dp
  have WG : G+r=W := Nat.sub_add_cancel rwid
  have mM : m≤M := Nat.le_add_right .. 
  have : NeZero m := ⟨Nat.ne_of_gt mp⟩
  have : NeZero M := ⟨Nat.ne_of_gt (mp.trans_le mM)⟩
  have : NeZero r := ⟨rp.ne'⟩
  have deep : 2^120*r^3≤M := depth.trans mM
  have sc : SampleScale r M d h (M-h) := sample_scale r M hr (by omega)
  have counts (a : Line K) : Fintype.card (Guards x a)=G := (total_guards x a).trans (by rw [rk])
  obtain ⟨wlen,nd,sat,ten,nextFresh,nextNine⟩ := alphabet_data S W wp
  have oldPos : 0<S.A0.length := by rwa [S.size]
  obtain ⟨A⟩ := stage_alphabet (x := x) (M := M) (controls S W) S.A0 S.size nd (wlen.trans (by rw [rk]))
    (fun a => by rw [counts])
  obtain ⟨b,big,lo,hi,eq⟩ := pars.basis
  subst gain
  have : NeZero (draws r (b^Wave.save)) :=
    ⟨(draws_bounds hr (gain_bounds big lo hi).1 (gain_bounds big lo hi).2.1).1.ne'⟩
  have cap : M≤r^4 := by
    have gw : G≤m := by
      have l := (width_room hr size remain width).2
      dsimp [G,W,D]
      have one : r*Fintype.card K ≤ 1000*r*(4*r+2*(2^60*r)+r*Fintype.card K+2) := by
        nlinarith [Nat.le_mul_of_pos_left (Fintype.card K) rp]
      omega
    exact le_trans (by dsimp only [M]; omega : M≤2*n) size.high
  obtain ⟨stock,cats,valid,supply,sub,compat,marg,avg⟩ := dense_catalogue r M hr res cap (stage_size size remain mM) b big lo hi odd pad
  have aligned : r∣M := Nat.modEq_zero_iff_dvd.mp ((pad.of_dvd (Nat.dvd_mul_right ..)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)))
  have bigr : Wave.floor≤r := pars.large
  obtain ⟨draw,E,sign,number⟩ := contour_count (x := x) A.embed sc (rfl : M=m+G) counts pars.large size remain
    width two period stock cats (fun q mem => ⟨(valid q mem).1.1,(valid q mem).2⟩) supply sub ev aligned (fun θ v hv => ⟨(valid v (sub θ hv)).1.1,marg θ v hv⟩) avg
  obtain ⟨L,ins,dis,floor,charge,ports⟩ := contour_inventory (cats := fun a => cats (draw a)) A
    (fun a q mem => (valid q (sub _ mem)).1) (fun a => compat (draw a)) sign rk bigr odd period aligned deep res oldPos nd sat
  clear aligned period
  have hsize : (controls S W++S.A0).length=(M+(d+2)-1)+2 := by rw [List.length_append,wlen,S.size]; dsimp only [M]; omega
  have three : 3≤(M+(d+2)-1)+2 := by omega
  have oldNine : 9∉S.A0 := fun mem => sat (List.mem_append_right _ mem)
  let B : Block S W := CanonicalSourceFamily.widthBlock _ _ (next m W) _ oldPos nd oldNine hsize three nextFresh nextNine ten L ins dis
  have exactCounts := CanonicalSourceFamily.widthBlock_counts _ _ (next m W) _ oldPos nd oldNine hsize three nextFresh nextNine ten L ins dis
  change B.sourceRows=_ ∧ B.sourceCharge=_ ∧ B.advancedCircles=_ at exactCounts
  have circlesEq := exactCounts.2.2.trans (circles_length L).symm
  have density := Sweep.density hr rk (rfl : m+G=M) (by omega) overhead (pay hi.1.symm number) floor
  rw [WG] at density
  obtain ⟨price,circle⟩ := inventory_price hr mM (by omega) floor charge ports
  exact ⟨B,exactCounts.1 ▸ density,by rw [exactCounts.1,exactCounts.2.1,circlesEq]; exact price,
    by rw [exactCounts.2.1,circlesEq]; exact circle⟩

end Sweep
