import Triad.FiniteLaw

/-! Draw finitely many coordinates of a dependent product. For
coordinates beyond the last track use arbitrary defaults. -/
namespace Barrier.Lottery
noncomputable section
open Finset
open scoped Classical

def defaultOf {α : Type} (p : Lottery α) : α := Classical.choose (p.choice (fun _ => 0))

variable {A : ℕ→Type} (p : (i : ℕ) → Lottery (A i)) {k n : ℕ}

def draws : ℕ → Lottery ((i : ℕ) → A i)
  | 0 => pure (fun i => defaultOf (p i))
  | n+1 => (draws n).bind (fun x => (p n).map (fun y => Function.update x n y))

theorem upto (f : (i : ℕ) → A i → ℝ) (x : (i : ℕ) → A i) (y : A n)
    (l : k≤n) :
    (∏ i∈range k, f i (Function.update x n y i))=∏ i∈range k, f i (x i) := by
  apply prod_congr rfl
  intro i m
  rw [Function.update_of_ne ((mem_range.mp m).trans_le l).ne]

theorem extend (g : ((i : ℕ) → A i) → ℝ) (h : ∀ x y, g (Function.update x n y)=g x) :
    (draws p (n+1)).avg g=(draws p n).avg g := by
  rw [draws]
  change (draws p n).avg (fun x => (p n).avg (fun y => g (Function.update x n y)))=_
  simp only [h,const]

theorem prod_last (f : (i : ℕ) → A i → ℝ) (r : A k → ℝ) (l : k<n) :
    (draws p n).avg (fun x => (∏ i∈range k, f i (x i))*r (x k))=
    (draws p k).avg (fun x => ∏ i∈range k, f i (x i))*(p k).avg r := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : k=n
    · subst n
      rw [draws]
      change (draws p k).avg (fun x => (p k).avg (fun y =>
        (∏ i∈range k, f i (Function.update x k y i))*r (Function.update x k y k)))=_
      simp only [upto f _ _ le_rfl,Function.update_self,mul,mul_right]
    rw [extend]
    · exact ih (by omega)
    intro x y
    rw [upto f _ _ (by omega : k≤n),Function.update_of_ne h]

theorem product (f : (i : ℕ) → A i → ℝ) (l : k≤n) :
    (draws p n).avg (fun x => ∏ i∈range k, f i (x i))=∏ i∈range k, (p i).avg (f i) := by
  induction k generalizing n with
  | zero => simp [const]
  | succ k ih =>
    simp_rw [prod_range_succ]
    rw [prod_last p f _ l,ih le_rfl]

theorem together (f : (i : ℕ) → A i → ℝ) (r : A k → ℝ) (l : k<n) :
    (draws p n).avg (fun x => (∏ i∈range k, f i (x i))*r (x k))=
    (∏ i∈range k, (p i).avg (f i))*(p k).avg r := by
  rw [prod_last p f r l,product p f le_rfl]

theorem every_flag (s : Finset ℕ) (P : ℕ → Prop) :
    flag (∀ i∈s, P i)=∏ i∈s, flag (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [flag]
  | insert i s h ih => simp only [forall_mem_insert,flag_and,ih,prod_insert h]

end
end Barrier.Lottery

