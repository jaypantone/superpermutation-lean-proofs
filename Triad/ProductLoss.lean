import Triad.Storage

/-! Losing one vector out of every coordinate alphabet. A finite
geometric bound is enough, both for phases and for child indices. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset

variable {ι : Type*} {S : Finset ι} {v : ι → ℝ}

theorem survival (h : ∀ i∈S, 0≤v i) (t : ∀ i∈S, v i≤1) :
    1-∑ i∈S, v i ≤ ∏ i∈S, (1-v i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s q ih =>
    rw [sum_insert q,prod_insert q]
    have u := h a (mem_insert_self _ _)
    have l := t a (mem_insert_self _ _)
    have d : ∀ i∈s, 0≤v i := fun _ e => h _ (mem_insert_of_mem e)
    have e := ih d (fun _ e => t _ (mem_insert_of_mem e))
    exact le_trans (by nlinarith [mul_nonneg u (sum_nonneg d)]) (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr l))

theorem half_product (f : ι → ℕ) (t : ∑ i∈S, 1/(3:ℝ)^f i ≤ 1/2) :
    ∏ i∈S, 3^(f i) ≤ 2*∏ i∈S, (3^(f i)-1 : ℕ) := by
  have one (i : ι) : 1≤(3:ℝ)^f i := one_le_pow₀ (by norm_num)
  have pos (i : ι) : 0<(3:ℝ)^f i := lt_of_lt_of_le zero_lt_one (one i)
  have r := survival (S:=S) (v:=fun i => 1/(3:ℝ)^f i)
    (fun _ _ => div_nonneg zero_le_one (pos _).le)
    (fun i _ => (div_le_one (pos _)).mpr (one _))
  have p : (1:ℝ)/2 ≤ ∏ i∈S, (1-1/(3:ℝ)^f i) := le_trans (by linarith) r
  have z (i : ι) : 1-1/(3:ℝ)^f i = (((3^f i-1:ℕ):ℝ))/(3:ℝ)^f i := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : (0:ℕ)<3)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      sub_div,div_self (pos _).ne']
  simp only [z,prod_div_distrib] at p
  have q := (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) (prod_pos fun i (_ : i∈S) => pos i)).mp p
  rw [one_mul,mul_comm] at q
  exact_mod_cast q

theorem geom (r n : ℕ) :
    ∑ i∈range n, 1/(3:ℝ)^(i+r) ≤ 2/3^r := by
  have h (n : ℕ) : (∑ i∈range n, 1/(3:ℝ)^(i+r))+2/3^(n+r)≤2/3^r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,show n+1+r=n+r+1 by omega,pow_succ]
      have t : 0<(3:ℝ)^(n+r) := by positivity
      rw [div_mul_eq_div_div]
      rw [div_eq_mul_inv (2:ℝ) (3^(n+r))] at ih ⊢
      rw [one_div ((3:ℝ) ^ (n+r))]
      linarith [inv_pos.mpr t]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (h n)

end
end Barrier.Lift.Wiring

