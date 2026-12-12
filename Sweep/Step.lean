import Sweep.Block

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.PaddedStep. -/
namespace Sweep
set_option exponentiation.threshold 5000
open CoefficientTwoPrecision StageState SourceUniverse Round4.AffineBlocks

private theorem align_stage (m G r : Nat) (hr : 4096≤r) :
    ∃ t≤r^2, Nat.ModEq (r*(r-2)) ((m+t)+G) r := by
  let L := r*(r-2)
  have lp : 0<L := Nat.mul_pos (by omega) (by omega)
  have : NeZero L := ⟨lp.ne'⟩
  let gap : ZMod L := (r:ZMod L)-((m:ZMod L)+G)
  have bound : L≤r^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  refine ⟨gap.val,gap.val_lt.le.trans bound,?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ L).mp
  push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [gap]; abel

private theorem normalized_step {gain m b n R r D W : Nat} (S : BuiltStage m) (B : Block S W)
    (hw : 0<W) (hm : 0<m) (base : b≤m) (top : m≤n) (rR : r≤R)
    (density : gain*D^2*risingCount m W≤2^1180*m*B.sourceRows)
    (price : (m:ℚ)*(B.sourceCharge+B.advancedCircles:Nat)≤(2+2.1/(r:ℚ))*B.sourceRows)
    (circle : m*B.advancedCircles≤r*B.sourceCharge) :
    let T := advance S hw B
    (T.p:ℝ)≤(S.p:ℝ)*Real.exp (-(((gain:ℝ)*(D:ℝ)^2)/(2^1180*(n:ℝ)))) ∧
    0≤(S.p:ℝ)-T.p ∧ 0≤(T.X:ℝ)-S.X ∧
    (b:ℝ)*((T.X:ℝ)-S.X)≤(2+2.1/(r:ℝ))*((S.p:ℝ)-T.p) ∧
    (b:ℝ)*((T.zmass:ℝ)-S.zmass)≤R*((T.X:ℝ)-S.X) := by
  intro T
  let U : ℝ := risingCount m W
  let f : ℝ := B.sourceRows/U
  let g : ℝ := ((B.sourceCharge:ℝ)+B.advancedCircles)/U
  let c : ℝ := B.advancedCircles/U
  have pp : 0≤(S.p:ℝ) := by exact_mod_cast S.p_nonneg
  have Upos : 0<U := by dsimp only [U]; exact_mod_cast risingCount_pos m W hm
  have fp : 0≤f := div_nonneg (Nat.cast_nonneg _) Upos.le
  have gp : 0≤g := div_nonneg (by positivity) Upos.le
  have pq : (T.p:ℝ)=(S.p:ℝ)*(1-f) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast] using congrArg (fun v : ℚ => (v:ℝ)) (advance_p S hw B)
  have xq : (T.X:ℝ)=(S.X:ℝ)+(S.p:ℝ)*g := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using congrArg (fun v : ℚ => (v:ℝ)) (advance_X S hw B)
  have zq : (T.zmass:ℝ)=(S.zmass:ℝ)+(S.p:ℝ)*c := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast] using congrArg (fun v : ℚ => (v:ℝ)) (advance_zmass S hw B)
  have npos : 0<(n:ℝ) := by exact_mod_cast hm.trans_le top
  have minf : ((gain:ℝ)*(D:ℝ)^2)/(2^1180*(n:ℝ))≤f := by
    apply (div_le_div_iff₀ (by positivity) Upos).mpr
    have de : ((gain:ℝ)*(D:ℝ)^2)*U≤2^1180*m*(B.sourceRows:ℝ) := by dsimp only [U]; exact_mod_cast density
    have top' : (m:ℝ)≤n := by exact_mod_cast top
    nlinarith only [de,mul_le_mul_of_nonneg_right top' (Nat.cast_nonneg (α := ℝ) B.sourceRows)]
  have cost : (b:ℝ)*g≤(2+2.1/(r:ℝ))*f := by
    dsimp only [g,f]; rw [← mul_div_assoc,← mul_div_assoc]; apply div_le_div_of_nonneg_right _ Upos.le
    have val := (Rat.cast_le (K := ℝ)).mpr price
    push_cast at val
    have bm : (b:ℝ)≤m := by exact_mod_cast base
    exact (mul_le_mul_of_nonneg_right bm (by positivity)).trans (by convert val using 1)
  have cir : (b:ℝ)*c≤R*g := by
    dsimp only [c,g]; rw [← mul_div_assoc,← mul_div_assoc]; apply div_le_div_of_nonneg_right _ Upos.le
    exact_mod_cast ((Nat.mul_le_mul_right _ base).trans circle).trans (Nat.mul_le_mul rR (Nat.le_add_right ..))
  rw [pq,xq,zq]; simp only [add_sub_cancel_left]
  have diff : (S.p:ℝ)-(S.p:ℝ)*(1-f)=(S.p:ℝ)*f := by ring
  rw [diff]
  refine ⟨mul_le_mul_of_nonneg_left ((by linarith only [minf] : 1-f≤ -(((gain:ℝ)*(D:ℝ)^2)/(2^1180*(n:ℝ)))+1).trans (Real.add_one_le_exp _)) pp,
    mul_nonneg pp fp,mul_nonneg pp gp,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left cost pp]
  · nlinarith only [mul_le_mul_of_nonneg_left cir pp]

/-- A width-one pad aligns the actual source before the affine step. Empty
steps after that block fill the unused part of the same width allowance,
giving deterministic epoch endpoints. -/
theorem extend {gain s m b n r : Nat} (S : BuiltStage m)
    (pars : Parameters r (2^s) gain) (odd : Odd r) (period : Radius.period∣r) (res : r%3=2)
    (size : Growth r n) (remain : n≤2*b) (base : b≤m)
    (room : m+r*(2^s+r)≤n) :
    ∃ T : BuiltStage (m+r*(2^s+r)), (T.p:ℝ)≤(S.p:ℝ)*Real.exp (-((gain:ℝ)*((2^s:Nat):ℝ)^2)/(2^1180*(n:ℝ))) ∧
      0≤(S.p:ℝ)-T.p ∧ 0≤(T.X:ℝ)-S.X ∧
      (b:ℝ)*((T.X:ℝ)-S.X)≤(2+2.1/(r:ℝ))*((S.p:ℝ)-T.p) ∧
      (b:ℝ)*((T.zmass:ℝ)-S.zmass)≤r*((T.X:ℝ)-S.X) := by
  classical
  let D := 2^s
  have hr := pars.hr
  have wide := pars.width
  have two := pars.two
  have field : s≠0 := by intro h; rw [h,pow_zero] at two; omega
  let K := GaloisField 2 s
  let : Fintype K := Fintype.ofFinite _
  obtain ⟨card,⟨x⟩⟩ := field_abscissas (r := r-3+3) s field (by omega)
  have Dcard : Fintype.card K=D := Nat.card_eq_fintype_card.symm.trans card
  obtain ⟨t,ht,align⟩ := align_stage m (r*D-r) r hr
  obtain ⟨P,p,x0,z⟩ := empty_to S t
  have span : r*(2^s+r)=r*D+r^2 := by dsimp only [D]; ring
  have inc : n≤2*(m+t) := by omega
  obtain ⟨B,dens,pr,cir⟩ := block_supply P x (gain:=gain) (by rw [Dcard]; exact pars) odd period res size inc (by omega) (by rwa [Dcard])
  have hp : 0<m+t := by have := P.valid.two; rw [P.size] at this; omega
  have Wp := Nat.mul_pos (by omega : 0<r) (Fintype.card_pos (α := K))
  let V := advance P Wp B
  have out := normalized_step (D := Fintype.card K) P B Wp hp (by omega : b≤m+t) (by omega : m+t≤n) (le_refl r) dens pr cir
  change (V.p:ℝ)≤_ ∧ _ at out
  obtain ⟨T,p',x',z'⟩ := empty_to V (r^2-t)
  have finish : (m+t+r*Fintype.card K)+(r^2-t)=m+r*(2^s+r) := by rw [Dcard,span]; omega
  refine ⟨T.reindex finish,?_⟩
  simpa only [BuiltStage.reindex_p,BuiltStage.reindex_X,BuiltStage.reindex_zmass,p',x',z',p,x0,z,Dcard,neg_div] using out

end Sweep
