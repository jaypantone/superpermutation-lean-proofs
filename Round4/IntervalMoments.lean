import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Round4.Catalogue

open Finset

/-- The first two moments of consecutive sites, with denominators cleared. -/
private theorem interval_sums {K : Type*} [CommRing K] (l : K) (a : Nat) :
    2 * (∑ i ∈ range a, (l + (i:K))) = (a:K)*(2*l+a-1) ∧
    6 * (∑ i ∈ range a, (l + (i:K))^2) =
      (a:K)*(6*l^2+6*l*(a-1)+(a-1)*(2*a-1)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨h1,h2⟩ := ih
    simp only [sum_range_succ, Nat.cast_succ]
    constructor
    · linear_combination h1
    · linear_combination h2

/-- The one-erasure catalogue in §1 uses two moments modulo a prime p.
If a nonempty interval of length less than p-1 has the same two moments
as that many copies of j, it consists solely of j. The interval may wrap. -/
theorem interval_of_two_moments {p : Nat} [Fact p.Prime] (l j : ZMod p) (a : Nat)
    (pos : 0 < a) (short : a+1 < p)
    (first : (∑ i ∈ range a, (l+(i:ZMod p))) = a*j)
    (second : (∑ i ∈ range a, (l+(i:ZMod p))^2) = a*j^2) :
    a = 1 ∧ l = j := by
  have nonzero (v : Nat) (hv : 0 < v) (hp : v < p) : (v:ZMod p) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    simp only [ZMod.val_natCast_of_lt hp, ZMod.val_zero] at hval
    omega
  have ha := nonzero a pos (by omega)
  obtain ⟨h1,h2⟩ := interval_sums l a
  rw [first] at h1
  rw [second] at h2
  have e1 : 2*j = 2*l+a-1 := by
    apply mul_left_cancel₀ ha
    linear_combination h1
  have e2 : 6*j^2 = 6*l^2+6*l*(a-1)+(a-1)*(2*a-1) := by
    apply mul_left_cancel₀ ha
    linear_combination h2
  have product : ((a:ZMod p)-1)*(a+1) = 0 := by
    linear_combination 3*(2*j+(2*l+a-1))*e1 - 2*e2
  have ha1 : a = 1 := by
    rcases mul_eq_zero.mp product with h | h
    · have hval := congrArg ZMod.val (sub_eq_zero.mp h)
      rw [ZMod.val_natCast_of_lt (show a < p by omega)] at hval
      apply hval.trans
      simpa only [Nat.cast_one] using
        (ZMod.val_natCast_of_lt (show 1 < p by omega) : ((1:Nat):ZMod p).val = 1)
    · exact False.elim (nonzero (a+1) (by omega) short (by simpa using h))
  subst a
  exact ⟨rfl, by simpa using first⟩

end Round4.Catalogue
