import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! A small deviation inequality on the full space of labelled positions.
Only the finite sums in the proof have to be exchanged with the catalogue. -/
namespace Crest
open Finset Real
variable {r n M : ℕ} {α : Type} [Fintype α]
attribute [local instance 10] Classical.propDecidable

def bits (r : ℕ) := Nat.log 2 r + 1
noncomputable def root (r : ℕ) := ⌈Real.sqrt (r:ℝ)⌉₊
noncomputable def reach (r : ℕ) := 128 * root r * bits r

theorem root_bounds (rp : 1≤r) : 1≤root r ∧ r≤(root r)^2 ∧ (root r:ℝ)≤2*√(r:ℝ) := by
  have h : (1:ℝ)≤r := by exact_mod_cast rp
  have q : (1:ℝ)≤√(r:ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact rp
  have b : √(r:ℝ) ≤ root r := Nat.le_ceil _
  have u : (root r:ℝ) < √(r:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨by exact_mod_cast q.trans b,?_,by linarith⟩
  exact_mod_cast (show (r:ℝ)≤(root r:ℝ)^2 by
    calc
      _ = (√(r:ℝ))^2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := by gcongr)

theorem product_bound (f : α → ℝ) (d : ℕ) (b : ℝ)
    (e : (∑ a, Real.exp (f a)) ≤ (Fintype.card α:ℝ)*Real.exp b) :
    (∑ x : Fin d → α, Real.exp (∑ i, f (x i))) ≤ (Fintype.card α:ℝ)^d*Real.exp (d*b) := by
  classical
  have power := pow_le_pow_left₀ (by positivity : 0≤∑ a, Real.exp (f a)) e d
  have h := Fintype.prod_sum (κ:=fun _ : Fin d => α) (fun _ a => Real.exp (f a))
  rw [prod_const,card_univ,Fintype.card_fin] at h
  rw [mul_pow,← Real.exp_nat_mul,h] at power
  simpa only [Real.exp_sum] using power

theorem one_term (f : α → ℝ) (mean : ∑ a, f a = 0)
    (S : ℝ) (sp : 1≤S) (unit : ∀ i, |f i|≤1/S) :
    (∑ i, Real.exp (f i))≤ (Fintype.card α:ℝ)*Real.exp (1/S^2) := by
  have u := (div_le_one (by linarith : 0<S)).mpr sp
  have point (a) : Real.exp (f a) ≤ f a + Real.exp (1/S^2) := by
    have w := Real.norm_exp_sub_one_sub_id_le (x:=f a) (by rw [Real.norm_eq_abs]; exact (unit a).trans u)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at w
    have v := pow_le_pow_left₀ (abs_nonneg _) (unit a) 2
    rw [div_pow,one_pow] at v
    linarith [(abs_le.mp w).2,Real.add_one_le_exp (1/S^2)]
  refine (sum_le_sum (fun a _ => point a)).trans_eq ?_
  rw [sum_add_distrib,mean,zero_add,sum_const,card_univ,nsmul_eq_mul]

theorem concentrated (rp : 1≤r) (dn : n≤r) (f : α → ℤ)
    (mean : ∑ a, f a=0) (lim : ∀ a, |f a| ≤ 2) :
    let A := (univ : Finset (Fin n → α)).filter fun x => (reach r:ℤ) ≤ ∑ i, f (x i)
    r^32*A.card ≤ (Fintype.card α)^n := by
  classical
  intro A
  let S : ℝ := root r
  obtain ⟨s1,s2,_⟩ := root_bounds rp
  have sp : 1≤S := by unfold S; exact_mod_cast s1
  have sn : 0<S := by linarith
  let g (a : α) := (f a:ℝ)/(2*S)
  have mean' : ∑ a, g a=0 := by unfold g; rw [← sum_div,← Int.cast_sum,mean]; simp
  have unit (a) : |g a|≤1/S := by
    have h : |(f a:ℝ)|≤2 := by exact_mod_cast lim a
    unfold g; rw [abs_div,abs_of_pos (by positivity : 0<2*S)]
    field_simp; linarith
  let L : ℝ := bits r
  have b1 : 1≤L := by unfold L; exact_mod_cast (show 1 ≤ bits r by unfold bits; omega)
  have expense := product_bound g n _ (one_term g mean' S sp unit)
  have few : (n:ℝ) ≤ S^2 := by unfold S; exact_mod_cast dn.trans s2
  have hi : (n:ℝ)*(1/S^2) ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]; exact few
  have low (x) (hx : x∈A) : 64*L ≤ ∑ i, g (x i) := by
    have h : 128*S*L ≤ ∑ i, (f (x i):ℝ) := by
      unfold L S; exact_mod_cast (show (128*root r*bits r:ℕ) ≤ ∑ i, f (x i) from (mem_filter.mp hx).2)
    unfold g; rw [← sum_div,le_div_iff₀ (by positivity)]; linarith
  have bound : A.card*Real.exp (64*L) ≤ (Fintype.card α:ℝ)^n*Real.exp 1 := by
    calc
      _ = ∑ _x∈A, Real.exp (64*L) := by simp
      _ ≤ ∑ x∈A, Real.exp (∑ i, g (x i)) := sum_le_sum fun x hx => Real.exp_le_exp.mpr (low x hx)
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)).trans
        (expense.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hi) (by positivity)))
  have leg : (r:ℝ)^32 ≤ Real.exp (32*L) := by
    rw [mul_comm,show L*32=↑(32:ℕ)*L by push_cast;ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    have lt : r < 2^bits r := Nat.lt_pow_succ_log_self (by decide) r
    have h : (r:ℝ)≤2^bits r := by exact_mod_cast lt.le
    unfold L; rw [← mul_one (↑(bits r):ℝ),Real.exp_nat_mul]
    exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have endp : (r:ℝ)^32*A.card ≤ (Fintype.card α:ℝ)^n := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos 1)
    calc
      _ = (A.card:ℝ) * ((r:ℝ)^32*Real.exp 1) := by ring
      _ ≤ (A.card:ℝ) * (Real.exp (32*L)*Real.exp 1) := by gcongr
      _ ≤ (A.card:ℝ) * Real.exp (64*L) := by rw [←Real.exp_add]; gcongr; linarith
      _ ≤ _ := bound
  exact_mod_cast endp

end Crest
