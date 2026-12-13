import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Sum the letter indicators on a suffix.  An edge replaces one copy of the
old mobile color by a copy of its cyclic successor.  Every suffix containing
the changed letter has the same counts after subtracting its mobile color.
-/
namespace Triad

abbrev Color := Fin 3
abbrev Tape (t : ℕ) := Fin t → Color

def up (c : Color) : Color := c + 1
def down (c : Color) : Color := c + 2

@[simp] theorem up_ne (c : Color) : up c ≠ c := by decide +revert
@[simp] theorem ne_up (c : Color) : c ≠ up c := (up_ne _).symm
@[simp] theorem down_up (c : Color) : down (up c) = c := by decide +revert
@[simp] theorem up_down (c : Color) : up (down c) = c := by decide +revert

def bit (a b : Color) : ℤ := if a = b then 1 else 0
@[simp] theorem bit_self (a : Color) : bit a a = 1 := by simp [bit]
@[simp] theorem bit_up (a : Color) : bit a (up a) = 0 := by simp [bit]
@[simp] theorem up_bit (a : Color) : bit (up a) a = 0 := by simp [bit]

variable {t : ℕ}

def tally (w : Tape t) (i : ℕ) (a : Color) : ℤ :=
  ∑ j : Fin t, if i ≤ j.val then bit (w j) a else 0

def level (w : Tape t) (c : Color) (i : ℕ) : ℤ :=
  tally w i (up c) - tally w i c

def Hit (w : Tape t) (c : Color) (i : ℕ) : Prop :=
  ∀ a b : Color, tally w i a - bit c a = tally w i b - bit c b

def Longest (w : Tape t) (c : Color) (h : ℕ) : Prop :=
  Hit w c h ∧ ∀ i, Hit w c i → h ≤ i

def Switch (w v : Tape t) (c : Color) (j : Fin t) : Prop :=
  w j = c ∧ v j = up c ∧ ∀ i, i ≠ j → w i = v i

theorem tally_end (w : Tape t) (h : ℕ) (hh : t ≤ h) (a : Color) :
    tally w h a = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [ite_eq_right (by omega)]

@[simp] theorem level_end (w : Tape t) (c : Color) : level w c t = 0 := by
  simp [level, tally_end w t le_rfl]

theorem Hit.height {w : Tape t} {c : Color} {h : ℕ} (hh : Hit w c h) :
    level w c h = -1 := by
  have e := hh c (up c)
  rw [bit_self, bit_up] at e
  unfold level
  omega

theorem Hit.lt {w : Tape t} {c : Color} {h : ℕ} (hh : Hit w c h) : h < t := by
  by_contra! hx
  have e := hh.height
  simp [level, tally_end w h hx] at e

theorem tally_succ (w : Tape t) (a : Color) (j : Fin t) :
    tally w j a = tally w (j.val+1) a + bit (w j) a := by
  unfold tally
  rw [← Finset.sum_ite_eq' (Finset.univ : Finset (Fin t)) j (fun i => bit (w i) a)
    |>.trans (ite_eq_left (Finset.mem_univ j))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : i = j
  · subst i
    simp
  · have : j.val ≤ i.val ↔ j.val + 1 ≤ i.val := by omega
    simp [this, e]

theorem level_succ (w : Tape t) (c : Color) (j : Fin t) :
    level w c (j.val+1) = level w c j + (bit (w j) c - bit (w j) (up c)) := by
  unfold level
  rw [tally_succ w _ j,tally_succ w _ j]
  omega

namespace Switch
variable {w v : Tape t} {c : Color} {j : Fin t}

theorem before (edge : Switch w v c j) (i : ℕ) (hi : i ≤ j.val) (a : Color) :
    tally w i a - bit c a = tally v i a - bit (up c) a := by
  unfold tally
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k : Fin t => if i ≤ k.val then bit (v k) a else 0)
         (Finset.mem_univ j)]
  have eq : ∑ k ∈ Finset.univ.erase j, (if i ≤ k.val then bit (w k) a else 0) =
      ∑ k ∈ Finset.univ.erase j, (if i ≤ k.val then bit (v k) a else 0) := by
    exact Finset.sum_congr rfl fun k hk => by rw [edge.2.2 _ (Finset.mem_erase.mp hk).1]
  rw [eq,ite_eq_left hi, ite_eq_left hi, edge.1, edge.2.1]
  omega

theorem after (edge : Switch w v c j) (i : ℕ) (hi : j.val < i) (a : Color) :
    tally w i a = tally v i a := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : k = j
  · subst k
    simp [hi.not_ge]
  · rw [edge.2.2 k e]

theorem hit (edge : Switch w v c j) (i : ℕ) (hi : i ≤ j.val) :
    Hit w c i ↔ Hit v (up c) i := by
  unfold Hit
  simp only [edge.before i hi]

theorem level_change (edge : Switch w v c j) (i : ℕ) :
    level v c i = level w c i + if i ≤ j.val then 2 else 0 := by
  unfold level
  split
  next h =>
    have a := edge.before i h c
    have b := edge.before i h (up c)
    simp only [bit_self, bit_up, up_bit] at a b
    omega
  next h =>
    rw [edge.after i (by omega), edge.after i (by omega), add_zero]
end Switch
end Triad
