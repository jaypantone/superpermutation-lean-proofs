import Arrow.Sequence

/-! Two different traversal orders cannot agree on both a completed
and an uncompleted slot while disagreeing on at most one slot. -/
namespace Arrow
open Round4.Catalogue
variable {k : ℕ}

theorem split_orders (hk : Sized k) (a b : ℕ) (j : Fin k)
    (eq : ∀ i : Fin k, i≠j → (i.val<a ↔ thirdRank (k-1) i.val<b))
    (i l : Fin k) (ni : i≠j) (nl : l≠j) (yes : i.val<a) (no : ¬l.val<a) : False := by
  have big := hk.big
  have div := hk.third
  have one := (eq i ni).mp yes
  have two := mt (eq l nl).mpr no
  have outside (u : ℕ) (hu : u<k) : u=j.val ∨ (u<a ↔ thirdRank (k-1) u<b) := by
    by_cases h : u=j.val
    · exact .inl h
    · exact .inr (eq ⟨u,hu⟩ (fun e => h (congrArg Fin.val e)))
  by_cases small : b≤k/3
  · have low : 2 ≤ i.val := by unfold thirdRank at one; split_ifs at one <;> omega
    have m := outside 0 (by omega)
    have n := outside 1 (by omega)
    norm_num [thirdRank] at m n; omega
  by_cases large : 2*(k/3)+1≤b
  · have high : l.val≤k-3 := by unfold thirdRank at two; split_ifs at two <;> omega
    have m := outside (k-1) (by omega)
    have n := outside (k-2) (by omega)
    unfold thirdRank at m n; split_ifs at m n <;> omega
  by_cases left : a≤k-5
  · have m := outside (k-2) (by omega)
    have n := outside (k-5) (by omega)
    unfold thirdRank at m n; split_ifs at m n <;> omega
  · have m := outside 1 (by omega)
    have n := outside 4 (by omega)
    norm_num [thirdRank] at m n; omega

theorem mixed_steps (hk : Sized k) (a b : ℕ) (x y : Bool) (j : Fin k)
    (eq : ∀ i : Fin k, i≠j → (visit k x i.val<a ↔ visit k y i.val<b))
    (i l : Fin k) (ni : i≠j) (nl : l≠j)
    (yes : visit k x i.val<a) (no : ¬visit k x l.val<a) : x=y := by
  cases x <;> cases y
  · rfl
  · exact False.elim (split_orders hk b a j (fun i h => (eq i h).symm) i l ni nl
      ((eq i ni).mp yes) (mt (eq l nl).mpr no))
  · exact False.elim (split_orders hk a b j eq i l ni nl yes no)
  · rfl

end Arrow
