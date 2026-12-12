import Round4.MarkedGaps

/-! Alternating sums on indexed and unindexed sets of sites. -/
namespace Radius
open Finset

variable {k J : ℕ}

def ord (a : Fin k → ℕ) (i : Fin k) : ℕ := (univ.filter fun l => a l < a i).card

def alt (J : ℕ) (a : Fin k → ℕ) : ZMod J :=
  ∑ i, (-1 : ZMod J) ^ ord a i * a i

theorem ord_lt (a : Fin k → ℕ) (i : Fin k) : ord a i < k := by
  let s := univ.filter fun l => a l < a i
  have h : s ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,fun h => by
    have m : i ∈ s := h ▸ mem_univ i
    exact lt_irrefl (a i) (mem_filter.mp m).2⟩
  simpa [ord,s] using card_lt_card h

theorem ord_strict {a : Fin k → ℕ} {i j : Fin k} (h : a i < a j) : ord a i < ord a j := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun v m => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp m).2 h⟩,?_⟩
  intro eq
  have m : i ∈ univ.filter (fun l => a l < a j) := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [← eq] at m; exact lt_irrefl (a i) (mem_filter.mp m).2

theorem ord_injective {a : Fin k → ℕ} (h : Function.Injective a) :
    Function.Injective (ord a) := by
  intro i j eq
  rcases lt_trichotomy (a i) (a j) with t|t|t
  · exact False.elim ((ord_strict t).ne eq)
  · exact h t
  · exact False.elim ((ord_strict t).ne eq.symm)

theorem sum_ord {α : Type} [AddCommMonoid α] {a : Fin k → ℕ} (h : Function.Injective a)
    (f : ℕ → α) : ∑ i, f (ord a i) = ∑ i ∈ range k, f i := by
  have z : univ.image (ord a) = range k := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (ord_lt a i)
    · rw [card_image_of_injective _ (ord_injective h)]; simp
  rw [← z, sum_image (ord_injective h).injOn]

theorem sign_power (m : ℕ) : (-1 : ZMod J)^m = 1 ∨ (-1 : ZMod J)^m = -1 := by
  induction m with
  | zero => exact Or.inl (pow_zero _)
  | succ m ih =>
    rw [pow_succ]; rcases ih with h|h <;> simp [h]

theorem alt_partial (m : ℕ) :
    (∑ i ∈ range m, (-1 : ZMod J)^i) = ((m%2:ℕ):ZMod J) := by
  suffices h : ∀ n : ℕ, (∑ i ∈ range n, (-1 : ZMod J)^i) = ((n%2:ℕ):ZMod J) ∧
      (-1 : ZMod J)^n = 1 - 2*((n%2:ℕ):ZMod J) from (h m).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,ih.1,ih.2]
    rcases show (n%2=0 ∧ (n+1)%2=1) ∨ (n%2=1 ∧ (n+1)%2=0) by omega with ⟨p,q⟩|⟨p,q⟩ <;>
      rw [p,q] <;> push_cast <;> constructor <;> ring

theorem alt_cancel (J : ℕ) (ev : Even k) {a : Fin k → ℕ} (h : Function.Injective a) :
    (∑ i, (-1 : ZMod J) ^ ord a i) = 0 := by
  rw [sum_ord h (fun j => (-1 : ZMod J)^j),alt_partial,Nat.even_iff.mp ev,Nat.cast_zero]

theorem alt_suffix (J : ℕ) (ev : Even k) {a : Fin k → ℕ} (h : Function.Injective a)
    (t : ℕ) (ht : t ≤ k) :
    (∑ i, (-1 : ZMod J) ^ ord a i * (if ord a i < t then 0 else 1)) = -↑(t%2) := by
  suffices hh : (∑ i, (-1 : ZMod J) ^ ord a i * (if ord a i < t then 0 else 1)) +
      (∑ i ∈ range t, (-1 : ZMod J)^i) = 0 by
    rw [alt_partial] at hh; exact eq_neg_of_add_eq_zero_left hh
  have sub : range t = (range k).filter (· < t) := by ext; simp; omega
  rw [sub,sum_filter,← sum_ord h (fun i => if i<t then (-1:ZMod J)^i else 0),← sum_add_distrib]
  apply Eq.trans _ (alt_cancel J ev h)
  apply sum_congr rfl; intro i _; split_ifs <;> simp

theorem ord_index {a : Fin k → ℕ} (h : StrictMono a) (i : Fin k) : ord a i = i.val := by
  have eq : univ.filter (fun l => a l < a i) = Iio i := by
    ext; simp [h.lt_iff_lt]
  rw [ord,eq,Fin.card_Iio]

theorem same_ord {a b : Fin k → ℕ} (cmp : ∀ i j, a i < a j ↔ b i < b j) : ord a = ord b := by
  funext i; simp [ord,cmp]

end Radius
