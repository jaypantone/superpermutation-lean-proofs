import Sweep.Budget

/-! The same field order works throughout a word. The bracket is quadratic
in the chosen (even) line-test parameter. -/
namespace Wave
open Sweep
set_option exponentiation.threshold 20000

def start (j : ℕ) := 3*(j*(j+1))+18*j

theorem bracket (n : ℕ) (hn : 50466870 ≤ Nat.log 2 n) :
    ∃ p : ℕ, 4096≤p ∧ Even (p+1+1) ∧
      2^(start (p+1+1))≤n ∧ n<2^(start (p+1+1+2)) := by
  let a (i : ℕ) := 4098+2*i
  let P (i : ℕ) := Nat.log 2 n < start (a i)
  have hit : ∃ i, P i := by
    refine ⟨Nat.log 2 n, ?_⟩
    unfold P start; dsimp only [a]; omega
  let i := Nat.find hit
  have yes : P i := Nat.find_spec hit
  have no : ¬P 0 := not_lt.mpr ((by decide : start (a 0)≤50466870).trans hn)
  have pos : 0 < i := Nat.pos_of_ne_zero (by intro zero; rw [zero] at yes; exact no yes)
  have before : ¬P (i-1) := Nat.find_min hit (show i-1 < i by omega)
  refine ⟨a (i-1)-2,by dsimp only [a]; omega,⟨2049+(i-1),by dsimp only [a]; omega⟩,?_,?_⟩
  · rw [show a (i-1)-2+1+1=a (i-1) by dsimp only [a]; omega]
    have nz : n ≠ 0 := by intro e; rw [e] at hn; simp at hn
    exact (Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt before)).trans (Nat.pow_log_le_self 2 nz)
  · rw [show a (i-1)-2+1+1+2=a i by dsimp only [a]; omega]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le (Nat.pow_le_pow_right (by decide : 0<2) yes)

variable [Plan]

theorem scale_exp : scale = 2^(1+12*Plan.p) := by
  rw [pow_add 2 1 (12*Plan.p), Nat.mul_comm 12 Plan.p, pow_mul 2 Plan.p 12]; rfl

theorem room : floor ≤ baseline+1 := by
  have hu : 1 ≤ U^2 := Nat.one_le_pow _ _ up
  have hu' : 2^128≤U^4 := (by decide : 2^128 ≤ 2^192).trans
    (ud.trans (by simpa only [pow_one] using Nat.pow_le_pow_right up (show 1≤4 by decide)))
  have h : 20+Plan.p*4≤units := by
    unfold units depth few; nlinarith [big]
  calc
    _ ≤ U^4+(514*U^2)^2 := Nat.add_le_add hu' (Nat.pow_le_pow_left (by unfold reach; omega) _)
    _ ≤ 2^20*U^4 := by nlinarith only [Nat.zero_le (U^4)]
    _ = 2^(20+Plan.p*4) := by rw [pow_add 2 20,pow_mul 2 Plan.p 4]
    _ ≤ baseline := Nat.pow_le_pow_right (by decide) h
    _ ≤ _ := Nat.le_succ _

theorem set_up {n : ℕ} (level : 2^(start depth)≤n) (hi : n<2^(start (depth+2))) :
    Growth (baseline+1) n := by
  have bound : baseline+1 ≤ 2^(units+1) := by
    have one := Nat.one_le_pow units 2 (by decide)
    rw [pow_succ]; unfold baseline; omega
  have core : scale*(baseline+1)^3 ≤ 2^(1+12*Plan.p+(units+1)*3) := by
    apply (Nat.mul_le_mul_left scale (Nat.pow_le_pow_left bound 3)).trans
    rw [scale_exp,←pow_mul 2 (units+1) 3,←pow_add]
  have bits : Crest.bits (baseline+1) ≤ 2^depth := by
    have low := Nat.pow_log_le_self 2 (show baseline+1≠0 by omega)
    have short := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (low.trans bound)
    have lim (l : ℕ) (hl : 20≤l) : l*(l+1)+2 ≤ 2^l := by
      induction l,hl using Nat.le_induction with
      | base => decide
      | succ l hl ih =>
        rw [pow_succ 2 l]
        exact (show (l+1)*(l+1+1)+2 ≤ (l*(l+1)+2)*2 by nlinarith).trans (Nat.mul_le_mul_right _ ih)
    exact (show Crest.bits (baseline+1) ≤ units+2 by unfold Crest.bits; omega).trans
      (lim depth (by have := long; omega))
  have pay : 1+12*Plan.p+(units+1)*3+depth ≤ start depth := by
    unfold start units; dsimp only [depth,few]; omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [Round4.Catalogue.radial,←pow_succ]
    exact core.trans ((Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans level)
  · have z : (1+12*Plan.p)*few+(units+1)*(3*depth+3) ≤ start depth*few := by
      dsimp only [start,units,depth,few]; nlinarith only [big]
    calc
      _ ≤ scale^few*(2^(units+1))^(3*depth+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
      _ = 2^((1+12*Plan.p)*few+(units+1)*(3*depth+3)) := by
        rw [scale_exp,←pow_mul 2 (1+12*Plan.p) few,←pow_mul 2 (units+1) (3*depth+3),←pow_add]
      _ ≤ 2^(start depth*few) := Nat.pow_le_pow_right (by decide) z
      _ = (2^(start depth))^few := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left level _
  · calc
      _ ≤ 2^(1+12*Plan.p+(units+1)*3)*2^depth := Nat.mul_le_mul core bits
      _ = 2^(1+12*Plan.p+(units+1)*3+depth) := (pow_add ..).symm
      _ ≤ 2^(start depth) := Nat.pow_le_pow_right (by decide) pay
      _ ≤ n := level
  · calc
      _ ≤ 2*2^(start (depth+2)) := Nat.mul_le_mul_left _ hi.le
      _ = 2^(start (depth+2)+1) := (pow_succ' ..).symm
      _ ≤ 2^(units*4) := Nat.pow_le_pow_right (by decide) (by unfold start units; nlinarith [long])
      _ = baseline^4 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _

end Wave
