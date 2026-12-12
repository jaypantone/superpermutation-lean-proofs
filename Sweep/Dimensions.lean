import Wave.Grid
import Sweep.Palette
import Round4.SectionOne

/-! Effective parameter choices. The gain factor depends on the lane. -/
variable [Wave.Plan]
namespace Sweep
set_option exponentiation.threshold 30000
open Round4.Catalogue Finset Real
variable {r M b g : ℕ}

def Suitable (b r : ℕ) := b = Wave.side ∧ b^(Wave.depth+1) ≤ r

theorem gain_bounds (big : 4096≤b) (_lo : r≤b^Wave.dims) (hi : Suitable b r) :
    0 < b^Wave.save ∧ b^Wave.save ≤ r ∧ 2^(Wave.units-12*Wave.depth) ≤ b^Wave.save := by
  have bp : 0<b := by omega
  refine ⟨by positivity,(Nat.pow_le_pow_right bp (by have := Wave.split; omega)).trans hi.2,?_⟩
  rw [hi.1]; exact Wave.spend

theorem log_cost (big : 4096≤b) (lo : r≤b^Wave.dims) (hi : Suitable b r) (rp : 0<r) :
    log (3*(r:ℝ)) ≤ 3*(b:ℝ)^2 := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have rr : (r:ℝ) ≤ (b:ℝ)^Wave.dims := by exact_mod_cast lo
  have ax : (Wave.dims:ℝ) ≤ b := by
    exact_mod_cast (show Wave.dims ≤ b by rw [hi.1]; exact (Nat.le_succ _).trans Wave.dside)
  have pd : 0<Wave.dims := by unfold Wave.dims; omega
  calc
    _ ≤ log ((3*(b:ℝ))^Wave.dims) := by
      apply Real.log_le_log (by positivity)
      rw [mul_pow]
      have h : (3:ℝ) ≤ 3^Wave.dims := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) (show 1≤Wave.dims from pd)
      exact mul_le_mul h rr (by positivity) (by positivity)
    _ = (Wave.dims:ℝ)*log (3*b) := by rw [Real.log_pow]
    _ ≤ (Wave.dims:ℝ)*(3*b) := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (show 0 < 3*(b:ℝ) by positivity)]) (by positivity)
    _ ≤ (b:ℝ)*(3*b) := by gcongr
    _ = _ := by ring

theorem bin_count (hr : 4096≤r) (stage : 2^120*r^3≤M)
    (big : 4096≤b) (lo : r≤b^Wave.dims) (hi : Suitable b r)
    (ht : g ≤ ⌈(M:ℝ)*log (3*(r:ℝ))/(r-3:ℕ)⌉₊) :
    bins (r-2) g M ≤ 32*b^4 := by
  have rp : 0<r := by omega
  have rM : r ≤ M := by
    have z := Nat.pow_le_pow_right rp (by decide : 1≤3); rw [pow_one] at z
    omega
  have mp : 0<M := by omega
  have r0 : 0 < (r:ℝ) := by exact_mod_cast rp
  have m0 : 0 < (M:ℝ) := by exact_mod_cast mp
  have bp : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (show 1≤b by omega))
  have d : 0 < ((r-3:ℕ):ℝ) := by exact_mod_cast (show 0<r-3 by omega)
  have upper : (g:ℝ) ≤ (M:ℝ)*log (3*r)/(r-3:ℕ)+1 := by
    have l : 0 ≤ log (3*(r:ℝ)) := log_nonneg (by exact_mod_cast (show 1≤3*r by omega))
    exact (Nat.cast_le.mpr ht).trans (Nat.ceil_lt_add_one (by positivity)).le
  have h : (g:ℝ)*((r-3:ℕ):ℝ) ≤ 4*(M:ℝ)*b^2 := by
    have p := mul_le_mul_of_nonneg_right upper d.le
    rw [add_mul,div_mul_cancel₀ _ d.ne',one_mul] at p
    have w := mul_le_mul_of_nonneg_left (log_cost big lo hi rp) m0.le
    have w' := mul_le_mul_of_nonneg_left bp m0.le
    have sm : ((r-3:ℕ):ℝ) ≤ M := by exact_mod_cast (show r-3≤M by omega)
    linarith
  have hh : g*(r-3) ≤ 4*M*b^2 := by exact_mod_cast h
  have c : 4*(r-2)*g/M ≤ 32*b^2 := by
    apply Nat.div_le_of_le_mul
    have y := Nat.mul_le_mul_right g (show 4*(r-2) ≤ 8*(r-3) by omega)
    exact y.trans ((show 8*(r-3)*g = 8*((r-3)*g) by ring).le.trans
      (by rw [Nat.mul_comm (r-3)]; exact (Nat.mul_le_mul_left 8 hh).trans_eq (by ring)))
  have z := Nat.pow_lt_pow_right (by omega : 1<b) (show 2<4 by decide)
  unfold bins; omega

def draws (r A : ℕ) := 2^1100*r^2/A

theorem full_palette (hr : 4096≤r) (stage : 2^120*r^3≤M)
    (big : 4096≤b) (lo : r≤b^Wave.dims) (hi : Suitable b r)
    (ht : g ≤ ⌈(M:ℝ)*log (3*(r:ℝ))/(r-3:ℕ)⌉₊) :
    colors (r-2) g M b Wave.dims ≤ draws r (b^Wave.save) := by
  have bp : 0<b := by omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0<b^Wave.save)).mpr
  have x : Wave.dims+1 ≤ b := by rw [hi.1]; exact Wave.dside
  have y : 2^Wave.dims = 4*b := by rw [hi.1]; unfold Wave.dims Wave.side; rw [pow_add]; ring
  have t : b^Wave.dims = b^(Wave.depth+1)*b := pow_succ b (Wave.depth+1)
  have a : b^12*b^Wave.save = b^(Wave.depth+1) := by rw [←pow_add,Wave.split]
  let C : ℕ := 32*7^15*16*4
  unfold colors Grid.period
  calc
    _ ≤ 32*b^4 * 7^15 * (4*b*b^2)^2 * (2*b)^Wave.dims * b^Wave.save := by
      have z := bin_count hr stage big lo hi ht
      gcongr
    _ = C*(b^12*b^Wave.save)*b^(Wave.depth+1) := by
      rw [mul_pow 2 b,y,t]; unfold C; ring
    _ = C*(b^(Wave.depth+1))^2 := by rw [a]; ring
    _ ≤ _ := Nat.mul_le_mul (by decide : C ≤ 2^1100) (Nat.pow_le_pow_left hi.2 2)

theorem draws_bounds {A : ℕ} (hr : 4096≤r) (ap : 0<A) (ar : A≤r) :
    0<draws r A ∧ 16*draws r A*A≤2^1104*r^2 := by
  unfold draws
  have gt : A≤r^2 := by nlinarith
  have lower : r^2≤2^1100*r^2 := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨(Nat.le_div_iff_mul_le ap).mpr (by omega),?_⟩
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 16 (Nat.div_mul_le_self _ _)).trans_eq (by ring)
end Sweep

