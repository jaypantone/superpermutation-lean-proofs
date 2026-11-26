import Round4.Rate
import Mathlib.Data.Nat.Log

namespace Round4.Rate
open Finset

def epochs (R : Nat) := Nat.clog 4 R+4

/-- Take the least odd multiple of 391 that clears both the local floor
and this epoch's dyadic precision. Here v is the initial precision in units of 391. -/
def units (v j : Nat) := max 11 (2*((((v-1)/2^j)+1)/2)+1)
def lane (v j : Nat) := 391*units v j

theorem lane_properties (a j : Nat) (large : 47≤2*a+1) :
    4096≤lane (2*a+1) j ∧ lane (2*a+1) j≤391*(2*a+1) ∧ Odd (lane (2*a+1) j) ∧
    391∣lane (2*a+1) j ∧ 391*(2*a+1)≤2^j*lane (2*a+1) j := by
  let v := 2*a+1
  let q := (v-1)/2^j
  have uq : units v j=max 11 (2*((q+1)/2)+1) := rfl
  have qv : q≤2*a := (Nat.div_le_self ..).trans (by dsimp [v]; omega)
  have u1 := le_max_left 11 (2*((q+1)/2)+1)
  have u2 := le_max_right 11 (2*((q+1)/2)+1)
  have oddU : Odd (units v j) := by rw [uq]; rcases max_choice 11 (2*((q+1)/2)+1) with e|e <;> rw [e] <;> first | exact ⟨5,by omega⟩ | exact ⟨(q+1)/2,by omega⟩
  have fit : v≤2^j*units v j := by
    have hn := Nat.lt_mul_div_succ (v-1) (show 0<2^j by positivity)
    have hq : q+1≤units v j := by rw [uq]; omega
    have z := Nat.mul_le_mul_left (2^j) hq
    dsimp only [q] at z; omega
  change 4096≤391*units v j ∧ _ 
  refine ⟨by rw [uq]; omega,Nat.mul_le_mul_left _ (by rw [uq]; apply max_le <;> omega),Odd.mul (by decide : Odd 391) oddU,dvd_mul_right ..,?_⟩
  exact (Nat.mul_le_mul_left 391 fit).trans_eq (by dsimp only [lane]; ring)

private theorem dyadic_total (v t : Nat) : ∑ j∈range t, v/2^j≤2*v := by
  induction t generalizing v with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']; simp only [pow_zero,Nat.div_one]
    have eq (j : Nat) : v/2^(j+1)=(v/2)/2^j := by rw [Nat.div_div_eq_div_mul,pow_succ']; 
    simp_rw [eq]; have h := ih (v/2); omega

private theorem units_total (v t : Nat) : ∑ j∈range t, units v j≤2*v+11*t := by
  have each j : units v j≤v/2^j+11 := by
    apply max_le (Nat.le_add_left 11 _)
    have h : (v-1)/2^j≤v/2^j := Nat.div_le_div_right (Nat.sub_le v 1)
    omega
  have sum := sum_le_sum (s := range t) (fun j _ => each j)
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at sum
  have h := dyadic_total v t; omega

private theorem long_epochs (j : Nat) (hj : 9≤j) : 4301*(j+4)≤4^(j-1) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have p : j=(j-1)+1 := by omega
    have eq : 4^j=4^(j-1)*4 := by conv_lhs => rw [p,pow_succ]
    rw [Nat.succ_sub_one,eq]; omega

set_option maxRecDepth 10000 in
private theorem small_total : ∀ v : Fin 168, 47≤v.val → v.val%2=1 →
    100*(∑ j∈range 12, units v.val j)≤395*v.val := by decide

set_option maxHeartbeats 1600000 in
/-- All epoch widths together leave the reserve used by the dense tail. -/
theorem lane_total (a : Nat) (large : 18377≤391*(2*a+1)) :
    100*(∑ j∈range (epochs (391*(2*a+1))), lane (2*a+1) j)≤395*(391*(2*a+1)) := by
  let v := 2*a+1
  let R := 391*v
  have eq (t : Nat) : (∑ j∈range t, lane v j)=391*∑ j∈range t, units v j := by rw [mul_sum]; rfl
  change 100*(∑ j∈range (epochs R), lane v j)≤395*R
  rw [eq]
  by_cases small : R≤65536
  · have J : epochs R=12 := by
      have upper := (Nat.clog_le_iff_le_pow (by decide : 1<4)).mpr (show R≤4^8 by omega)
      have lower := (Nat.lt_clog_iff_pow_lt (by decide : 1<4)).mpr (show 4^7<R by change 4^7<391*(2*a+1); omega)
      dsimp [epochs]; omega
    rw [J]; have vsmall : v<168 := by dsimp [R] at small; omega
    have h := small_total ⟨v,vsmall⟩ (by dsimp [v]; omega) (by dsimp [v]; omega)
    change 100*(∑ j∈range 12, units v j)≤395*v at h
    calc
      _ = 391*(100*(∑ j∈range 12, units v j)) := by ring
      _ ≤ 391*(395*v) := Nat.mul_le_mul_left _ h
      _ = 395*R := by dsimp only [R]; ring
  · have lt := (Nat.lt_clog_iff_pow_lt (by decide : 1<4)).mpr (show 4^8<R by omega)
    have big : 1<R := by omega
    have budget := (long_epochs (Nat.clog 4 R) lt).trans (Nat.pow_pred_clog_lt_self (b := 4) (by decide) big).le
    have s := units_total v (epochs R); change 4301*epochs R≤R at budget
    dsimp only [R] at *; omega

end Round4.Rate
