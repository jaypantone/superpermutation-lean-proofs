import Sweep.Constants
import Radius.Touch
import Radius.Forecast

variable [Wave.Plan]
namespace Sweep
open Wave
open Real Round4.Catalogue
set_option exponentiation.threshold 20000
variable {r m n D : ℕ}

theorem crossing_price (hr : 4096≤r) (stage : Growth r n) (remain : n≤2*m) (width : D≤r) :
    200*(2*(r*D)*(r*(r*(Radius.horizon r+2)))^11) ≤ m^10 := by
  have t : Radius.horizon r+2 ≤ reach := by
    dsimp only [Radius.horizon,reach]; nlinarith [up]
  have h : 400*reach^11 ≤ budget^10 := calc
    _ = (400*512^11)*U^22 := by unfold reach; ring
    _ ≤ U^98*U^22 := Nat.mul_le_mul_right _ ((by decide : 400*512^11 ≤ 2^192).trans
      (ud.trans (by simpa only [pow_one] using Nat.pow_le_pow_right up (show 1≤98 by decide))))
    _ = _ := by unfold budget; rw [←pow_add,←pow_mul U 12 10]
  calc
    _ ≤ 200*(2*(r*r)*(r*(r*reach))^11) := by gcongr
    _ = (400*reach^11)*r^24 := by ring
    _ ≤ budget^10*r^30 := Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) (by decide))
    _ = (budget*r^3)^10 := by rw [mul_pow,←pow_mul r 3 10]
    _ ≤ _ := Nat.pow_le_pow_left (by rw [pow_succ r 2]; exact (ample stage remain).1) _

private theorem numeric : 800*(U^5)^depth ≤ budget^few := by
  have e : 1+5*depth ≤ 12*few := by dsimp [depth,few]; omega
  calc
    _ ≤ U^1*(U^5)^depth := Nat.mul_le_mul_right _ (by rw [pow_one]; exact (by decide : 800≤2^192).trans ud)
    _ = U^(1+5*depth) := by rw [pow_add U 1 (5*depth),pow_mul U 5 depth]
    _ ≤ U^(12*few) := Nat.pow_le_pow_right up e
    _ = _ := by unfold budget; rw [pow_mul]

private theorem high (stage : Growth r n) (remain : n≤2*m) :
    200*(4*r^3*(U^5*r^3)^depth) ≤ m^few := by
  have x : 200*(4*r^3*(U^5*r^3)^depth) = 800*(U^5)^depth*r^(3*depth+3) := by
    rw [mul_pow,←pow_mul r,pow_add]; ring
  rw [x]
  exact (Nat.mul_le_mul_right _ numeric).trans (ample stage remain).2

theorem one_price (stage : Growth r n) (remain : n≤2*m) (width : D≤r) :
    200*(2*r*(r*D)*(16*r^2*reach*(32*U*r))^depth) ≤ m^few := by
  have lim : 16*r^2*reach*(32*U*r) ≤ U^5*r^3 := by
    calc
      _ = ((16*512*32)*U^3)*r^3 := by unfold reach; ring
      _ ≤ (U^2*U^3)*r^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((by decide : 16*512*32≤2^192).trans (ud.trans (by simpa only [pow_one] using Nat.pow_le_pow_right up (show 1≤2 by decide)))))
      _ = _ := by rw [←pow_add]
  have small : 2*r*(r*D) ≤ 4*r^3 := calc
    _ ≤ 4*r*(r*r) := by gcongr; decide
    _ = _ := by ring
  exact (Nat.mul_le_mul_left 200 (Nat.mul_le_mul small
    (Nat.pow_le_pow_left lim _))).trans (high stage remain)

theorem lines_price (hr : 4096≤r) (stage : Growth r n) (remain : n≤2*m) (width : D≤r) :
    200*(4*r*(r*D*(reach*r)*(2^67*(reach*90112)))^depth) ≤ m^few := by
  have lim : r*D*(reach*r)*(2^67*(reach*90112)) ≤ U^5*r^3 := calc
    _ ≤ r*r*(reach*r)*(2^67*(reach*90112)) := by gcongr
    _ = ((512*2^67*512*90112)*U^4)*r^3 := by unfold reach; ring
    _ ≤ (U*U^4)*r^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((by decide : 512*2^67*512*90112≤2^192).trans ud))
    _ = _ := by rw [←pow_succ']
  have a : r ≤ r^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<r) (show 1≤3 by decide)
  exact (Nat.mul_le_mul_left 200 (Nat.mul_le_mul (Nat.mul_le_mul_left 4 a)
    (Nat.pow_le_pow_left lim _))).trans (high stage remain)

theorem guard_price (stage : Growth r n) (remain : n≤2*m) :
    200*(2^20*r^3*Crest.bits r) ≤ m := by
  have h := stage.inflate.trans remain
  apply (Nat.mul_le_mul_left_iff (by decide : 0<2)).mp
  rw [←mul_assoc,←mul_assoc,←mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((by decide : 2*200*2^20≤2^120).trans (budget_lb.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)))))) h
end Sweep
