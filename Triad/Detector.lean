import Triad.Versions
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Modular mass and count signals on actual intervals of natural heights.
The detector result does not assume that the proposed turn was a match,
or even that the algorithm would try its block. -/
namespace Barrier
open Finset
noncomputable section

abbrev Digit := ZMod 3
abbrev Mass := ℕ → Digit

structure MassEdit (y x : Mass) (h : ℕ) : Prop where
  same : ∀ i, i ≠ h → x i = y i
  add : y h = x h + 1

def strength (x : Grades) (r i : ℕ) : Digit := if r ≤ x i then 1 else 0

def signal (x : Grades) (m : Mass) (g H r : ℕ) : Digit × Digit :=
  (∑ i ∈ Icc g (hit x g H r), m i, ∑ i ∈ Icc g H, strength x r i)

variable {g h H r t : ℕ} {x y z : Grades} {mx my mz : Mass}

theorem single_diff {A : Finset ℕ} {u v : Mass} (mem : h ∈ A)
    (eq : ∀ i ∈ A, i ≠ h → u i = v i)
    (total : ∑ i ∈ A, u i = ∑ i ∈ A, v i) : u h = v h := by
  have rem : ∑ i ∈ A.erase h, u i = ∑ i ∈ A.erase h, v i := by
    refine sum_congr rfl (fun i hi => eq i ?_ ?_)
    · exact (mem_erase.mp hi).2
    · exact (mem_erase.mp hi).1
  rw [← add_sum_erase _ u mem,← add_sum_erase _ v mem,rem] at total
  exact add_right_cancel total

theorem strength_iff (i : ℕ) :
    strength x r i = strength z r i ↔ (r ≤ x i ↔ r ≤ z i) := by
  by_cases a : r ≤ x i <;> by_cases b : r ≤ z i <;> simp [strength,a,b]

theorem Arrival.permitted (a : Arrival y x g h H) (e : Edit y z t)
    (cx : MassEdit my mx h) (cz : MassEdit my mz t)
    (sig : ∀ r, Weak r → signal x mx g H r = signal z mz g H r) :
    g ≤ t ∧ t ≤ barrier y g H := by
  by_contra bad
  obtain ⟨r,hr,eq,he,eb⟩ := a.outside e (by omega)
  have total : (∑ i ∈ Icc g (hit x g H r), mx i) =
      ∑ i ∈ Icc g (hit z g H r), mz i := congrArg Prod.fst (sig r hr)
  rw [← eq] at total
  have gh := a.start
  have ex : mx h = mz h := by
    refine single_diff (mem_Icc.mpr ⟨gh,he⟩) ?_ total
    intro i hi ne
    rw [cx.same _ ne,cz.same _ (by have := mem_Icc.mp hi; omega)]
  rw [cz.same h (by omega)] at ex
  have zero : (1 : Digit) = 0 := by
    have k : mx h + 1 = mx h + 0 := by rw [← cx.add,add_zero,ex]
    exact add_left_cancel k
  exact one_ne_zero zero

theorem Arrival.forced (a : Arrival y x g h H) (e : Edit y z t)
    (th : t ≤ h) (hr : Weak r) (sig : signal x mx g H r = signal z mz g H r) :
    ∀ bit, forecast x g H r bit = forecast z g H r bit := by
  refine a.pred_eq hr ?_ ?_
  · intro i gi _
    by_cases ih : i = h
    · subst i
      apply (strength_iff h).mp
      refine single_diff (mem_Icc.mpr ⟨a.start,a.stop⟩) ?_ (congrArg Prod.snd sig)
      intro j hj jh
      exact (strength_iff j).mpr (a.inside_off e th hr (mem_Icc.mp hj).1 jh)
    exact a.inside_off e th hr gi ih
  · intro i hi _
    rw [a.same _ (by omega),e.same _ (by omega)]

/-- Both conclusions needed before the local matching argument. The prior
36-trit prediction equality supplies the three signal equalities. -/
theorem detector (a : Arrival y x g h H) (e : Edit y z t)
    (cx : MassEdit my mx h) (cz : MassEdit my mz t)
    (sig : ∀ r, Weak r → signal x mx g H r = signal z mz g H r) :
    (g ≤ t ∧ t ≤ barrier y g H) ∧
    (t ≤ h → ∀ r, Weak r → ∀ bit, forecast x g H r bit = forecast z g H r bit) :=
  ⟨a.permitted e cx cz sig,fun th r hr => a.forced e th hr (sig r hr)⟩

end
end Barrier
