import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Serpentine paths. A point pair with the coordinate sum and squared-norm
sum of one step must coincide with that step up to order. -/
namespace Sweep.Grid
open Finset

def digit (b i : ℕ) : ℤ :=
  if i / b % 2 = 0 then ↑(i % b) else ↑b - 1 - ↑(i % b)

def point (b : ℕ) : (d : ℕ) → ℕ → Fin d → ℤ
  | 0, _ => Fin.elim0
  | d+1, i => Fin.cons (α := fun _ => ℤ) (digit b i) (point b d (i/b))

variable {b d i j : ℕ}

theorem bounds (hb : 0 < b) (i : ℕ) (u : Fin d) :
    0 ≤ point b d i u ∧ point b d i u < b := by
  induction d generalizing i with
  | zero => exact u.elim0
  | succ d ih =>
    cases u using Fin.cases with
    | zero =>
      simp only [point,Fin.cons_zero,digit]
      have := Nat.mod_lt i hb
      split <;> omega
    | succ u => simpa only [point,Fin.cons_succ] using ih (i/b) u

theorem point_inj (hb : 0 < b) (hi : i < b^d) (hj : j < b^d)
    (e : point b d i = point b d j) : i = j := by
  induction d generalizing i j with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ d ih =>
    rw [pow_succ, ← Nat.div_lt_iff_lt_mul hb] at hi hj
    have eq : i / b = j / b := ih hi hj (by
      funext u
      simpa only [point,Fin.cons_succ] using congrFun e u.succ)
    have a := congrFun e 0
    simp only [point,Fin.cons_zero,digit,eq] at a
    have w := Nat.mod_add_div i b
    rw [eq] at w
    have t := Nat.mod_add_div j b
    split at a <;> omega

def sq {d : ℕ} (x : Fin d → ℤ) := ∑ u, (x u)^2

theorem square_bounds (hb : 0 < b) (i : ℕ) :
    0 ≤ sq (point b d i) ∧ sq (point b d i) ≤ (d:ℤ)*b^2 := by
  constructor
  · unfold sq; exact sum_nonneg fun _ _ => sq_nonneg _
  · have h := sum_le_sum (s := univ) (g := fun _ : Fin d => (b:ℤ)^2)
       (fun u _ => pow_le_pow_left₀ (bounds hb i u).1 (bounds hb i u).2.le 2)
    simpa [sq] using h

theorem step (hb : 0 < b) (i : ℕ) (hi : i+1 < b^d) :
    sq (point b d (i+1) - point b d i) = 1 := by
  induction d generalizing i with
  | zero => simp at hi
  | succ d ih =>
    rw [pow_succ, ← Nat.div_lt_iff_lt_mul hb] at hi
    rw [sq,Fin.sum_univ_succ]
    simp only [Pi.sub_apply,point,Fin.cons_zero,Fin.cons_succ]
    have A := Nat.mod_add_div i b
    have B := Nat.mod_add_div (i+1) b
    have p := Nat.mod_lt i hb
    have q := Nat.mod_lt (i+1) hb
    by_cases c : b ∣ i+1
    · have E : (i+1)/b = i/b + 1 := by simp [Nat.succ_div,c]
      rw [E] at hi
      have H := ih (i/b) hi
      have dd : digit b (i+1) = digit b i := by
        rw [E,Nat.mul_add,mul_one] at B
        unfold digit
        rw [E]; split_ifs <;> omega
      rw [E,dd,sub_self]
      simpa [sq] using H
    · have E : (i+1)/b = i/b := by simp [Nat.succ_div,c]
      rw [E] at B ⊢
      have dd : digit b (i+1) - digit b i = 1 ∨ digit b (i+1) - digit b i = -1 := by
        unfold digit
        rw [E]; split <;> omega
      rcases dd with h|h <;> simp [h]

theorem energy (x y : Fin d → ℤ) :
    sq (x+y) + sq (x-y) = 2*(sq x + sq y) := by
  simp only [sq,Pi.add_apply,Pi.sub_apply,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem equal_step (x y s t : Fin d → ℤ)
    (e : x+y = s+t) (f : sq x + sq y = sq s + sq t) (near : sq (s-t) = 1) :
    x = s ∧ y = t ∨ x = t ∧ y = s := by
  have h : sq (x-y) = 1 := by
    have w := energy x y
    rw [e,f] at w
    linarith [energy s t]
  have fact (a b : Fin d → ℤ) (q : sq (a-b) = 1) (i : Fin d) :
      -1 ≤ a i - b i ∧ a i - b i ≤ 1 := by
    have u : (a i - b i)^2 ≤ 1 := calc
      _ ≤ sq (a-b) := single_le_sum (f := fun j => ((a-b) j)^2)
          (fun j _ => sq_nonneg _) (mem_univ i)
      _ = _ := q
    constructor <;> nlinarith
  have ex : ∃ i, s i ≠ t i := by
    by_contra! w
    have z : s = t := funext w
    simp [z,sq] at near
  obtain ⟨u,w⟩ := ex
  have off : ∀ i, i ≠ u → s i = t i := by
    have r : ∑ i ∈ univ.erase u, ((s - t) i)^2 + ((s - t) u)^2 = 1 :=
      (sum_erase_add _ _ (mem_univ u)).trans near
    intro i ne
    have p := single_le_sum (f := fun j => ((s-t) j)^2)
        (fun j _ => sq_nonneg _) (mem_erase.mpr ⟨ne,mem_univ i⟩)
    simp only [Pi.sub_apply] at p r
    have wu : 1 ≤ (s u - t u)^2 := by
      have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr w)
      omega
    nlinarith [sq_nonneg (s i - t i)]
  have z (i : Fin d) : x i = s i ∧ y i = t i ∨ x i = t i ∧ y i = s i := by
    have l := congrFun e i
    simp only [Pi.add_apply] at l
    have := fact x y h i
    have := fact s t near i
    omega
  rcases z u with l|l
  · left; constructor <;> funext i <;> by_cases v : i=u
    all_goals first | subst i; exact l.1 | subst i; exact l.2 | have := off i v; have := z i; omega
  · right; constructor <;> funext i <;> by_cases v : i=u
    all_goals first | subst i; exact l.1 | subst i; exact l.2 | have := off i v; have := z i; omega
end Sweep.Grid
