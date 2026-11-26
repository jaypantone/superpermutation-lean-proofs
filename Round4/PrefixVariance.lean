import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace Round4.Catalogue
open Finset
variable {J d : Nat}

def countBelow (w : Fin d → Fin J) (x : Nat) : ℝ := ∑ i, if (w i).val < x then (1:ℝ) else 0

noncomputable def centered (w : Fin d → Fin J) (x : Nat) : ℝ := countBelow w x - d*((x:ℝ)/J)

theorem interval_count (a b : Nat) (hb : b≤J) :
    (univ.filter fun t : Fin J => a ≤ t.val ∧ t.val<b).card = b-a := by
  let S := univ.filter (fun t : Fin J => a≤t.val ∧ t.val<b)
  have eq : S.image Fin.val = Ico a b := by
    ext k; constructor
    · intro m; obtain ⟨t,ht,rfl⟩ := mem_image.mp m; exact mem_Ico.mpr (mem_filter.mp ht).2
    · intro m; obtain ⟨lo,hi⟩ := mem_Ico.mp m
      exact mem_image.mpr ⟨⟨k,hi.trans_le hb⟩,mem_filter.mpr ⟨mem_univ _,lo,hi⟩,rfl⟩
  simpa [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] using congrArg card eq

theorem below_count (x : Nat) (hx : x≤J) : (univ.filter fun t : Fin J => t.val<x).card=x := by
  simpa using interval_count 0 x hx

private theorem sum_cons (f : (Fin (d+1) → Fin J) → ℝ) :
    ∑ w, f w = ∑ a : Fin J, ∑ v : Fin d → Fin J, f (Fin.cons a v) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => Fin J)
  rw [← e.sum_comp f,Fintype.sum_prod_type]; rfl

/-- Exact first and second moments for a fixed truncated threshold. -/
theorem prefix_moments (d x : Nat) (jp : 0<J) (hx : x≤J) :
    (∑ w : Fin d → Fin J, centered w x) = 0 ∧
    (∑ w : Fin d → Fin J, (centered w x)^2) = (J:ℝ)^d*d*((x:ℝ)/J)*(1-(x:ℝ)/J) := by
  let p := (x:ℝ)/J
  let g (a : Fin J) : ℝ := (if a.val<x then 1 else 0)-p
  have jp' : 0<(J:ℝ) := by exact_mod_cast jp
  have pJ : p*(J:ℝ)=x := div_mul_cancel₀ _ jp'.ne'
  have ones : (∑ a : Fin J, if a.val<x then (1:ℝ) else 0) = x := by
    rw [← sum_filter]; simp [below_count x hx]
  have ones2 : (∑ a : Fin J, (if a.val<x then (1:ℝ) else 0)^2) = x := by
    simpa [ite_pow] using ones
  have mean : (∑ a, g a) = 0 := by simp [g,sum_sub_distrib,ones]; linarith
  have var : (∑ a, (g a)^2) = (J:ℝ)*p*(1-p) := by
    simp only [g,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,ones,ones2,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith [congrArg (·*p) pJ]
  induction d with
  | zero => simp [centered,countBelow]
  | succ d ih =>
    have cons (a : Fin J) (w : Fin d → Fin J) :
        centered (Fin.cons a w) x = g a + centered w x := by
      simp only [centered,countBelow,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,g,p,Nat.cast_add,Nat.cast_one]; ring
    obtain ⟨m,v⟩ := ih
    constructor
    · rw [sum_cons]
      simp only [cons,sum_add_distrib,m,add_zero,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,← mul_sum,mean,mul_zero]
    · rw [sum_cons]
      simp only [cons,add_sq,sum_add_distrib,← mul_sum,m,mul_zero,add_zero,v,
        sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,var,Nat.cast_add,
        Nat.cast_one,pow_succ (J:ℝ) d]
      dsimp [p]; ring

end Round4.Catalogue
