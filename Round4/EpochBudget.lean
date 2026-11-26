import Round4.EpochWidths
import Round4.SectionOne
import Round4.DenseEndpoint


namespace Round4.Rate
open Finset CoefficientTwoPrecision

def start (n R : Nat) := n-n/R
def steps (n R D r : Nat) := n/(4*R^2*(D+r))
def used (n R D r : Nat) := steps n R D r*(r*(D+r))

theorem initial_range {n R : Nat} (hr : 18377≤R) (size : scale^2*R^13≤n^2) :
    n*(R-1)≤start n R*R ∧ n≤2*start n R ∧ 49≤start n R := by
  have depth : 1000000000000*R^6≤n := Round4.Catalogue.catalogue_stage_size (by omega) le_rfl size
    (Nat.mul_le_mul_left _ (Nat.sub_le R 1)) le_rfl
  have a := Nat.div_mul_le_self n R
  have b := Nat.mul_le_mul_left (n/R) (by omega : 2≤R)
  have c := Nat.one_le_pow 6 R (by omega)
  dsimp [start]; rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_one]; omega

/-- The integer floor in the epoch schedule leaves enough steps for
a contraction by four. The proof keeps the floor and both sources of slack. -/
theorem epoch_exposure {n R D r : Nat} (hr : 18377≤R) (rR : r≤R)
    (size : scale^2*R^13≤n^2) (lo : 6*2^20*R^2≤D) (hi : D≤12*2^20*R^2) :
    Real.exp (-((steps n R D r:ℕ):ℝ)*((D:ℝ)^2/(2^20*(n:ℝ))))≤1/4 := by
  let N := steps n R D r
  let L := 4*R^2*(D+r)
  have rp : 0<R := by omega
  have rq : R≤R^2 := by simpa only [pow_one] using Nat.pow_le_pow_right rp (by decide : 1≤2)
  have dp : 0<D := by omega
  have hp : 0<L := by dsimp [L]; positivity
  have depth : 1000000000000*R^6≤n := Round4.Catalogue.catalogue_stage_size (by omega) le_rfl size (Nat.mul_le_mul_left _ (Nat.sub_le R 1)) le_rfl
  have cap : 100*L≤n := calc
    _ ≤ 100*(4*R^2*((12*2^20+1)*R^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 5033165200*R^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul (by decide : 5033165200≤1000000000000) (Nat.pow_le_pow_right rp (by decide : 4≤6))).trans depth
  have many : 100≤N := (Nat.le_div_iff_mul_le hp).mpr cap
  have trunc : n≤L*(N+1) := (Nat.lt_mul_div_succ n hp).le
  have ncost : 100*n≤101*N*L := (Nat.mul_le_mul_left _ trunc).trans (by
    have h := Nat.mul_le_mul_right L (by omega : 100*(N+1)≤101*N)
    nlinarith only [h])
  have width : 100*(D+r)≤101*D := by omega
  have num : 10000*n≤40804*N*R^2*D := by
    have a := Nat.mul_le_mul_left 100 ncost
    have b := Nat.mul_le_mul_left (404*N*R^2) width
    dsimp only [L] at a; nlinarith only [a,b]
  have ret : 7*2^20*n≤5*N*D^2 := by
    have a := Nat.mul_le_mul_left (7*2^20) num
    have b := Nat.mul_le_mul_left (50000*N*D) lo
    nlinarith only [a,b,Nat.zero_le (N*R^2*D)]
  have np : 0<(n:ℝ) := by have h := Nat.one_le_pow 6 R rp; exact_mod_cast (show 0<n by omega)
  have e : (7:ℝ)/5≤(N:ℝ)*((D:ℝ)^2/(2^20*(n:ℝ))) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (by convert ret using 1 <;> ring : 7*(2^20*n)≤N*D^2*5)
  have four : (4:ℝ)≤Real.exp (7/5) := calc
    _ ≤ ((7/640:ℝ)+1)^128 := by norm_num1
    _ ≤ (Real.exp (7/640))^128 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 128
    _ = Real.exp (7/5) := by rw [← Real.exp_nat_mul]; norm_num
  change Real.exp (-(N:ℝ)*_)≤_
  rw [neg_mul,Real.exp_neg,one_div]; apply inv_anti₀ (by norm_num)
  exact four.trans (Real.exp_le_exp.mpr e)

theorem epoch_width {n R D r : Nat} : 4*R^2*used n R D r≤n*r := by
  have h := Nat.mul_le_mul_right r (Nat.div_mul_le_self n (4*R^2*(D+r)))
  dsimp only [used,steps]; convert h using 1 <;> ring

/-- A deterministic boundary after j epochs. -/
def boundary (n R D v j : Nat) := start n R + ∑ i∈range j, used n R D (lane v i)

theorem boundary_succ (n R D v j : Nat) :
    boundary n R D v (j+1)=boundary n R D v j+used n R D (lane v j) := by
  simp only [boundary,sum_range_succ,Nat.add_assoc]

theorem reserve {n a D : Nat} (large : 18377≤391*(2*a+1)) (size : scale^2*(391*(2*a+1))^13≤n^2) :
    let R := 391*(2*a+1)
    ∀ j≤epochs R, boundary n R D (2*a+1) j≤tailStart n := by
  intro R j hj
  let U := ∑ i∈range j, used n R D (lane (2*a+1) i)
  have pos : 0<R := by dsimp [R]; omega
  have total := lane_total a large
  have sub := sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => Nat.zero_le (lane (2*a+1) i))
  have widths : 100*(∑ i∈range j, lane (2*a+1) i)≤395*R := (Nat.mul_le_mul_left _ sub).trans total
  have budget : 4*R^2*U≤n*∑ i∈range j, lane (2*a+1) i := by
    dsimp only [U]; rw [mul_sum,mul_sum]; exact sum_le_sum (fun i _ => epoch_width)
  have u : 80*R*U≤79*n := by
    apply (Nat.mul_le_mul_left_iff (show 0<5*R by positivity)).mp
    have h := Nat.mul_le_mul_left 100 budget; have w := Nat.mul_le_mul_left n widths; nlinarith only [h,w]
  have depth : 1000000000000*R^6≤n := Round4.Catalogue.catalogue_stage_size (by omega) le_rfl size (Nat.mul_le_mul_left _ (Nat.sub_le R 1)) le_rfl
  have big : (3200*R)^2≤n := by
    rw [mul_pow]; exact (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide : 2≤6))).trans depth
  have hn : 64≤n := by have := Nat.one_le_pow 6 R pos; omega
  have len := binaryLength_square_le n hn
  have prod : 3200*R*binaryLength n≤n := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
    rw [mul_pow,sq n]; exact Nat.mul_le_mul big len
  have lengthPos : 1≤binaryLength n := by simp [binaryLength]
  have save : 80*R*(tailLength n)≤n := by
    dsimp [tailLength]; nlinarith only [prod,Nat.mul_le_mul_left R lengthPos]
  have fits : (U+tailLength n)*R≤n := by nlinarith only [u,save]
  have rem := (Nat.le_div_iff_mul_le pos).mpr fits
  change start n R+U≤tailStart n
  have arithmetic (s t q k : Nat) (rem : s+t≤q) (cap : q≤k) : k-q+s≤k-t := by omega
  exact arithmetic U (tailLength n) (n/R) n rem (Nat.div_le_self ..)

end Round4.Rate
