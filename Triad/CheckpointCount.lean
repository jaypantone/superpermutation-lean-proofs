import Triad.Dates
import Triad.HookSupply

/-! A finite inventory of distinct checkpoints, with the resulting
loss estimate for a family of actual closed trails. -/
namespace Barrier.Lap
noncomputable section
open Hooks Finset Assemble

def data (b : ℕ) := univ.sigma palette ×ˢ sites b
theorem inventory (b : ℕ) : (data b).card=2*4^14*(sites b).card := by
  rw [data,card_product,card_sigma]
  have e (x : U) : (palette x).card=33554432 := by have := color_count x;omega
  simp only [e,sum_const,card_univ,sixteen,smul_eq_mul]
  rfl

theorem checkpoints {b : ℕ} (big : 9≤b) :
    ∃ S : List (Checkpoint (4*b) anchor), S.Nodup ∧ S.length=2*4^14*(sites b).card := by
  have mem (t : ↥(data b)) : t.val.1.2∈palette t.val.1.1 :=
    (mem_sigma.mp (mem_product.mp t.property).1).2
  have pick (t : ↥(data b)) :=
    make_code big (mem t) (mem_product.mp t.property).2
  choose c e using pick
  have one : Function.Injective c := by
    intro i j h
    have m := e i
    rw [h] at m
    have k := m.unique (mem i) (mem j) (e j)
    exact Subtype.ext (Prod.ext (Sigma.ext k.1 (heq_of_eq k.2.1)) k.2.2)
  exact ⟨_,(nodup_toList univ).map one,by
    rw [List.length_map,length_toList,card_univ,Fintype.card_coe,inventory]⟩

def rows (b : ℕ) := 2*4^14*(sites b).card*(2*b*(2*(2*b)+77))

theorem rows_bound (b : ℕ) :
    (4*b)*(4*b)^16 ≤ (4*b)*rows b+1708*Ext.ext (4*b) 16 := by
  calc
    _ = 4^17 * (b*b^14) * b^2 := by ring
    _ ≤ 4^17 * (b*(sites b).card+427*b^14)* b^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (block_supply b))
    _ = 4*b * (2*4^14*(sites b).card*(2*b*(2*(2*b))))+1708*(4*b)^16 := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))) (Nat.mul_le_mul_left _ (Ext.lower _ _))

theorem rate {b Z : ℕ} (e : Ext.ext (4*b) 16=rows b+Z) :
    (4*b)*Z ≤ 1828*Ext.ext (4*b) 16 := by
  have up := Ext.upper (4*b) 16
  rw [show Ext.triangles 16=120 by decide] at up
  have d := congrArg (4*b*·) e
  rw [Nat.mul_add] at d
  have := rows_bound b
  omega

theorem full_inventory (b : ℕ) :
    ∃ S : List (Checkpoint (4*b) anchor), S.Nodup ∧ S.length=2*4^14*(sites b).card := by
  by_cases big : 9≤b
  · exact checkpoints big
  have e : sites b=∅ := by
    apply eq_empty_of_forall_notMem
    intro v h
    have := room h 0
    omega
  exact ⟨[],.nil,by simp [e]⟩

end
end Barrier.Lap

