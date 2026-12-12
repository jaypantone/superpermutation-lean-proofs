import Sweep.Final
import Quantitative.DenseStageIteration

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.DenseEndpoint. -/
namespace Sweep
set_option exponentiation.threshold 5000
open Round4.Rate (baseline)
open CoefficientTwoPrecision StageState

/-- Accumulate the actual dense-stage charge and circle estimates using
the decrease of pending mass at each step. -/
private theorem dense_budget {b : Nat} (S : BuiltStage b) (hb : 49≤b) (i : Nat) :
    let T := DenseStageIteration.stages S hb i
    (b:ℚ)*(T.X-S.X)≤8*(S.p-T.p) ∧ (b:ℚ)^2*(T.zmass-S.zmass)≤32*(S.p-T.p) := by
  intro T
  induction i with
  | zero => simp [T]
  | succ i ih =>
    let U := DenseStageIteration.stages S hb i
    obtain ⟨p,x,z⟩ := DenseStageIteration.step_values S hb i
    let a : ℚ := b+3*i
    have bp : 0<(b:ℚ) := by exact_mod_cast (show 0<b by omega)
    have ba : (b:ℚ)≤a := le_add_of_nonneg_right (by positivity)
    have ap := bp.trans_le ba
    have up := U.p_nonneg
    change T.p≤3/4*U.p at p; change T.X-U.X≤(8/a)*(U.p-T.p) at x
    change T.zmass-U.zmass≤8*U.p/(a*(a+1)) at z
    have drop : 0≤U.p-T.p := by linarith
    have cost : b*(T.X-U.X)≤8*(U.p-T.p) := by
      have slope : 8/a≤8/(b:ℚ) := div_le_div_of_nonneg_left (by norm_num) bp ba
      have val := x.trans (mul_le_mul_of_nonneg_right slope drop)
      rw [div_mul_eq_mul_div,le_div_iff₀ bp] at val; linarith only [val]
    have circ : (b:ℚ)^2*(T.zmass-U.zmass)≤8*U.p := by
      have den : (b:ℚ)^2≤a*(a+1) := by rw [sq]; exact mul_le_mul ba (by linarith) bp.le ap.le
      have val := z.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) den)
      rw [le_div_iff₀ (by positivity)] at val; linarith only [val]
    change (b:ℚ)*(U.X-S.X)≤_ ∧ (b:ℚ)^2*(U.zmass-S.zmass)≤_ at ih
    constructor <;> nlinarith only [ih.1,ih.2,p,cost,circ]

/-- A sparse-stage endpoint with the published reserve is sufficient
for the whole joined word. Padding and the 12 binary-length dense
steps are carried out on actual Stage data. -/
theorem complete_word {m n R r : Nat} (S : BuiltStage m) (hr : 18377≤R)
    (width : R≤r) (size : Growth r n) (reserve : m≤tailStart n) (half : n≤2*m) (large : 49≤m)
    (spent : (n:ℝ)*(S.X:ℝ)≤(2+3.15/R)/(1-0.51/(R:ℝ)))
    (circles : (n:ℝ)*(S.zmass:ℝ)≤6*r/n)
    (pending : (S.p:ℝ)≤1/(4096*(R:ℝ))) :
    ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
      (w.length:ℝ)≤baseline n+(2+4175/(1000*(R:ℝ)))*(n-4).factorial := by
  let b := tailStart n
  have fit : m+(b-m)=b := by omega
  obtain ⟨P,p0,x0,z0⟩ := empty_to S (b-m)
  let U := P.reindex fit
  have pu : U.p=S.p := (BuiltStage.reindex_p ..).trans p0
  have xu : U.X=S.X := (BuiltStage.reindex_X ..).trans x0
  have zu : U.zmass=S.zmass := (BuiltStage.reindex_zmass ..).trans z0
  have hb : 49≤b := large.trans reserve
  have nb : n≤2*b := half.trans (Nat.mul_le_mul_left 2 reserve)
  have endSize : (b+3*denseBlocks n)+3=n := by
    have room : tailLength n≤n := by dsimp [b,tailStart] at hb; omega
    dsimp [b,tailStart,tailLength,denseBlocks] at *; omega
  let T := DenseStageIteration.stages U hb (denseBlocks n)
  have nn : 0<n := by omega
  have rp : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have np : 0<(n:ℝ) := by exact_mod_cast nn
  have n2 : (n:ℝ)≤2*b := by exact_mod_cast nb
  have hp : 0≤(T.p:ℝ) := by exact_mod_cast T.p_nonneg
  have paid : (4096*(R:ℝ))*(S.p:ℝ)≤1 := by have h := (le_div_iff₀ (by positivity)).mp pending; linarith only [h]
  have p1 : U.p≤1 := by
    rw [pu]; apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_one]
    apply pending.trans; apply (div_le_one (by positivity)).mpr
    have hh : (18377:ℝ)≤R := by exact_mod_cast hr
    linarith
  have pend := dense_pending_lt_inverse_cube n nn (fun i => (DenseStageIteration.stages U hb i).p)
    (by simpa using p1) (fun i _ => (DenseStageIteration.step_values U hb i).1)
  have hpq : T.p≤1/(n:ℚ)^3 := pend.le
  have pend' : (T.p:ℝ)≤1/(n:ℝ)^3 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hpq
  obtain ⟨x,z⟩ := dense_budget U hb (denseBlocks n)
  change (b:ℚ)*(T.X-U.X)≤_ at x; change (b:ℚ)^2*(T.zmass-U.zmass)≤_ at z
  rw [xu,pu] at x; rw [zu,pu] at z
  have x' : (b:ℝ)*((T.X:ℝ)-S.X)≤8*((S.p:ℝ)-T.p) := by exact_mod_cast x
  have z' : (b:ℝ)^2*((T.zmass:ℝ)-S.zmass)≤32*((S.p:ℝ)-T.p) := by exact_mod_cast z
  have price : (n:ℝ)*((T.X:ℝ)-S.X)≤1/(256*(R:ℝ)) := by
    by_cases h : 0≤(T.X:ℝ)-S.X
    · rw [le_div_iff₀ (by positivity)]
      have val : (n:ℝ)*((T.X:ℝ)-S.X)≤16*(S.p:ℝ) := by nlinarith only [x',hp,mul_le_mul_of_nonneg_right n2 h]
      nlinarith only [paid,mul_le_mul_of_nonneg_right val rp.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos np.le (le_of_not_ge h)).trans (by positivity)
  have circ : (n:ℝ)*((T.zmass:ℝ)-S.zmass)≤8/((n:ℝ)*R) := by
    by_cases h : 0≤(T.zmass:ℝ)-S.zmass
    · rw [le_div_iff₀ (by positivity)]
      have ns := pow_le_pow_left₀ np.le n2 2
      have val : (n:ℝ)^2*((T.zmass:ℝ)-S.zmass)≤128*(S.p:ℝ) := by nlinarith only [z',hp,mul_le_mul_of_nonneg_right ns h]
      nlinarith only [paid,mul_le_mul_of_nonneg_right val rp.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos np.le (le_of_not_ge h)).trans (by positivity)
  have pendEnd : (n:ℝ)*(T.p:ℝ)≤1/(n:ℝ)^2 := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0<(n:ℝ)^2)).mp
    have h := (le_div_iff₀ (by positivity)).mp pend'
    rw [one_div_mul_cancel (by positivity : (n:ℝ)^2≠0)]; nlinarith only [h]
  have endWord := final_word T hr width (by rwa [endSize]) (by rw [endSize]; linarith only [spent,price])
    (by rw [endSize]; linarith only [circles,circ]) (by rw [endSize]; exact pendEnd)
  rw [endSize] at endWord
  exact endWord

end Sweep
