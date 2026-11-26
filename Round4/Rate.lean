import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Challenge
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! From the precision-indexed estimate (9) of the effective proof to its exact
rate and onset. The stage estimate is an explicit premise. -/
namespace Round4.Rate

def scale : Nat := 3 * 2^53
def onset : Nat := 141089932134383763795094681710210024888237833

/-- Both integer inequalities defining the rounded-up square root. -/
theorem onset_exact :
    (onset - 1)^2 < scale^2 * 18377^13 ∧ scale^2 * 18377^13 ≤ onset^2 := by decide

private theorem bracket (n : Nat) (hn : onset ≤ n) :
    ∃ j : Nat, let R := 18377 + 782*j
               scale^2 * R^13 ≤ n^2 ∧ n^2 < scale^2 * (R+782)^13 := by
  let P (i : Nat) := n^2 < scale^2 * (18377 + 782*i)^13
  have existsP : ∃ i, P i := by
    refine ⟨n+1, ?_⟩
    let t := 18377 + 782*(n+1)
    have hnt : n < t := by dsimp [t]; omega
    calc
      n^2 < t^2 := Nat.pow_lt_pow_left hnt (by decide)
      _ ≤ t^13 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ scale^2 * t^13 := Nat.le_mul_of_pos_left _ (by decide)
  let i := Nat.find existsP
  have hi : P i := Nat.find_spec existsP
  have low : scale^2 * 18377^13 ≤ n^2 :=
    onset_exact.2.trans (Nat.pow_le_pow_left hn 2)
  have hi0 : i ≠ 0 := by
    intro h
    apply (not_lt_of_ge low)
    simpa only [P, h, Nat.mul_zero, Nat.add_zero] using hi
  obtain ⟨j, hj⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  have hprev : ¬P j := Nat.find_min existsP (show j < i by omega)
  refine ⟨j, Nat.le_of_not_lt hprev, ?_⟩
  change n^2 < scale^2 * (18377 + 782*i)^13 at hi
  rw [hj] at hi
  simpa [Nat.mul_add, Nat.add_assoc] using hi

/-- The coefficient and precision bound needed for an actual word at each n. -/
theorem precision_for_word (n : Nat) (hn : onset ≤ n) :
    ∃ R : Nat, 18377 ≤ R ∧ (∃ j : Nat, R = 391 * (2*j+1)) ∧
      scale^2 * R^13 ≤ n^2 ∧
      (5213 : ℝ) / (1000 * R) ≤ 1833 * (n : ℝ)^(-(2/13 : ℝ)) := by
  obtain ⟨j, hlo, hhi⟩ := bracket n hn
  let R := 18377 + 782*j
  have hR : 18377 ≤ R := by dsimp [R]; omega
  refine ⟨R, hR, ⟨j+23, by dsimp [R]; omega⟩, hlo, ?_⟩
  have hRreal : (18377:ℝ) ≤ R := by exact_mod_cast hR
  have hn0 : 0 < (n : ℝ) := by
    have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < onset) hn
    exact_mod_cast hn'
  have hhi' : (n:ℝ)^2 ≤ (scale:ℝ)^2 * ((R:ℝ)+782)^13 := by exact_mod_cast hhi.le
  let c : ℝ := 5213 * 19159 / 18377
  have hc : (scale:ℝ)^2 * c^13 ≤ (1833000:ℝ)^13 := by norm_num [c, scale]
  have hr : 5213*((R:ℝ)+782) ≤ c*R := by dsimp [c]; linarith
  have hroot : ((n:ℝ)^(2/13:ℝ))^13 = (n:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have hprod : 5213 * (n:ℝ)^(2/13:ℝ) ≤ 1833000 * R := by
    apply le_of_pow_le_pow_left₀ (n := 13) (by decide) (by positivity)
    calc
      (5213 * (n:ℝ)^(2/13:ℝ))^13 = 5213^13 * (n:ℝ)^2 := by rw [mul_pow, hroot]
      _ ≤ 5213^13 * ((scale:ℝ)^2 * ((R:ℝ)+782)^13) := by gcongr
      _ = (scale:ℝ)^2 * (5213 * ((R:ℝ)+782))^13 := by rw [mul_pow]; ring
      _ ≤ (scale:ℝ)^2 * (c*R)^13 := by gcongr
      _ = ((scale:ℝ)^2 * c^13) * (R:ℝ)^13 := by rw [mul_pow, mul_assoc]
      _ ≤ (1833000:ℝ)^13 * (R:ℝ)^13 := by gcongr
      _ = _ := (mul_pow _ _ _).symm
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith

def baseline (n : Nat) : ℝ :=
  (n.factorial : ℝ) + (n-1).factorial + (n-2).factorial

/-- The precision-indexed covering-word estimate in §5, equation (9).
The remaining geometric construction must prove this proposition. -/
def PrecisionWordBound : Prop :=
  ∀ n R : Nat, 18377 ≤ R → (∃ j : Nat, R = 391 * (2*j+1)) →
    scale^2 * R^13 ≤ n^2 → ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
      (w.length : ℝ) ≤ baseline n + (2 + 5213 / (1000 * (R:ℝ))) * (n-4).factorial

def EffectiveUpper : Prop :=
  ∀ n : Nat, onset ≤ n → ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
    (w.length : ℝ) ≤ baseline n + (2 + 1833 * (n:ℝ)^(-(2/13:ℝ))) * (n-4).factorial

theorem effective_of_precision (construction : PrecisionWordBound) : EffectiveUpper := by
  intro n hn
  obtain ⟨R, hr, oddMultiple, hscale, hrate⟩ := precision_for_word n hn
  obtain ⟨w, covers, length⟩ := construction n R hr oddMultiple hscale
  refine ⟨w, covers, length.trans ?_⟩
  gcongr

end Round4.Rate
