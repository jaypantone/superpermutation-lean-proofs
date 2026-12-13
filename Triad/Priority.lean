import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! A backwards priority computation in which earlier choices remain fixed. -/
namespace Passage
variable {ι : Type*} {X : Type*}

def winner (test : X → ι → Option ι → Prop) [DecidableRel' : ∀ x i j, Decidable (test x i j)]
    (x : X) : List ι → Option ι
  | [] => none
  | i :: l => let j := winner test x l; if test x i j then some i else j

section
variable {test : X → ι → Option ι → Prop} [∀ x i j, Decidable (test x i j)] {x y : X} {i : ι}

theorem later {l : List ι} (h : ∀ k ∈ l, ∀ j, test x k j ↔ test y k j) :
    winner test x l = winner test y l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [winner,e,h a List.mem_cons_self]

theorem wins {l r : List ι}
    (h : test x i (winner test x r))
    (b : ∀ k ∈ l, ¬test x k (some i)) :
    winner test x (l ++ i :: r) = some i := by
  induction l with
  | nil => simp [winner,h]
  | cons a l ih =>
    have e := ih (fun k hk => b k (List.mem_cons_of_mem _ hk))
    simp only [List.cons_append,winner] at *
    simp [e,b a List.mem_cons_self]

theorem preserved {l r : List ι}
    (hy : test y i (winner test x r))
    (b : ∀ k ∈ l, ¬test x k (some i))
    (h : ∀ k ∈ r, ∀ j, test x k j ↔ test y k j)
    (a : ∀ k ∈ l, test x k (some i) ↔ test y k (some i)) :
    winner test y (l ++ i :: r) = some i := by
  apply wins
  · rwa [← later h]
  · exact fun k hk q => b k hk ((a k hk).mpr q)

end
end Passage

