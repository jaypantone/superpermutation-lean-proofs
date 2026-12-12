import Radius.Brush

namespace Radius
open Finset Round4.Catalogue Round4.RendererRanks
variable {k M T : ℕ} [NeZero M] {z : Fin k → ZMod M} {y : Fin k → Fin M}

abbrev Pattern (T : ℕ) (z : Fin k → ZMod M) (y : Fin k → Fin M) :=
  (nearOrigin T z → Bool) × (nearPairs T z y → Bool)

def pattern (T : ℕ) (z : Fin k → ZMod M) (y : Fin k → Fin M) (a : Fin k → ℕ) : Pattern T z y :=
  (fun i => passed (z i.val) (a i.val),fun p => decide (cutAt (z p.val.1) (a p.val.1) ≤ (y p.val.2).val))

omit [NeZero M] in
theorem pattern_card (ha : Apart T z)
    (few : (nearPairs T z y).card ≤ 10) : Fintype.card (Pattern T z y) ≤ 2048 := by
  simp only [Pattern,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((Nat.add_le_add (origin_card ha) few) : _ ≤ 11)

variable {a b : Fin k → ℕ}

theorem wrap_eq (ha : ∀ i, a i ≤ T+1) (hb : ∀ i, b i ≤ T+1)
    (eq : pattern T z y a = pattern T z y b) (i) :
    passed (z i) (a i) = passed (z i) (b i) := by
  by_cases touch : i ∈ nearOrigin T z
  · exact congrFun (congrArg Prod.fst eq) ⟨i,touch⟩
  have x : ¬passed (z i) (a i) := fun p =>
    touch (mem_filter.mpr ⟨mem_univ _,passes_origin _ _ (ha i) p⟩)
  have x' : ¬passed (z i) (b i) := fun p =>
    touch (mem_filter.mpr ⟨mem_univ _,passes_origin _ _ (hb i) p⟩)
  simp_all only [Bool.not_eq_true]

theorem guard_eq (room : T+1 ≤ M) (ha : ∀ i, a i ≤ T+1) (hb : ∀ i, b i ≤ T+1)
    (eq : pattern T z y a = pattern T z y b) (i l) :
    cutAt (z i) (a i) ≤ (y l).val ↔ cutAt (z i) (b i) ≤ (y l).val := by
  by_cases touch : (i,l) ∈ nearPairs T z y
  · have h := congrFun (congrArg Prod.snd eq) ⟨(i,l),touch⟩
    simpa [pattern] using h
  have w := wrap_eq ha hb eq i
  constructor
  · intro h; by_contra! no
    exact touch (mem_filter.mpr ⟨mem_univ _,changes_at _ _ _ _ (ha i) (hb i) room w h no⟩)
  · intro h; by_contra! no
    exact touch (mem_filter.mpr ⟨mem_univ _,changes_at _ _ _ _ (hb i) (ha i) room w.symm h no⟩)

theorem far (apart : Apart T z) (i j : Fin k) (le : (z i).val < (z j).val) :
    (z i).val + (T+1) < (z j).val := by
  by_contra! no
  have distinct : i ≠ j := fun h => by subst j; exact lt_irrefl _ le
  apply distinct (apart _ _ ((z j).val-(z i).val) 0 (by omega) (by omega) ?_)
  rw [Nat.cast_sub le.le,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Nat.cast_zero]; abel

theorem slot_eq (room : T+1 ≤ M) (apart : Apart T z)
    (ha : ∀ i, a i ≤ T+1) (hb : ∀ i, b i ≤ T+1)
    (eq : pattern T z y a = pattern T z y b) (i j) :
    cutAt (z i) (a i) < cutAt (z j) (a j) ↔ cutAt (z i) (b i) < cutAt (z j) (b j) := by
  by_cases same : i=j
  · subst j; simp
  have ne : (z i).val ≠ (z j).val := fun h => same (apart i j 0 0 (by omega) (by omega)
    (by rw [ZMod.val_injective M h]))
  have sep : (z i).val+(T+1)<(z j).val ∨ (z j).val+(T+1)<(z i).val :=
    (lt_or_gt_of_ne ne).imp (far apart _ _) (far apart _ _)
  have dist (l m) (neq : l ≠ m) : (z l).val + (T+1) < M + (z m).val := by
    have := (z l).val_lt
    by_contra! bad
    apply neq (apart l m (M+(z m).val-(z l).val) 0 (by omega) (by omega) ?_)
    rw [Nat.cast_sub (by omega : (z l).val ≤ M+(z m).val),Nat.cast_add,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_self,Nat.cast_zero]; abel
  have ij := dist i j same; have ji := dist j i (Ne.symm same)
  have ai := ha i; have aj := ha j; have bi := hb i; have bj := hb j
  have zi := (z i).val_lt; have zj := (z j).val_lt
  rw [cut_eq _ _ (ai.trans room),cut_eq _ _ (aj.trans room),cut_eq _ _ (bi.trans room),
    cut_eq _ _ (bj.trans room),wrap_eq ha hb eq i,wrap_eq ha hb eq j]
  have sameWrap (l) : M ≤ (z l).val + a l ↔ M ≤ (z l).val + b l := by
    simpa [passed] using wrap_eq ha hb eq l
  have wi := sameWrap i; have wj := sameWrap j
  simp only [passed,decide_eq_true_eq]
  split_ifs with a1 b1 b2
  · have u := wi.mpr a1; have v := wj.mpr b1; omega
  · have u := wi.mpr a1; have v := mt wj.mp b1; omega
  · have u := mt wi.mp a1; have v := wj.mpr b2; omega
  · omega

theorem same_motion (room : T+1 ≤ M) (ha : ∀ i, a i ≤ T+1) (hb : ∀ i, b i ≤ T+1)
    (eq : pattern T z y a = pattern T z y b) (i) :
    (cutAt (z i) (a i):ℤ) - cutAt (z i) (b i) = (a i:ℤ)-b i := by
  have w := wrap_eq ha hb eq i
  rw [cut_eq _ _ ((ha i).trans room),cut_eq _ _ ((hb i).trans room),w]
  split
  · next h =>
    have : M ≤ (z i).val + b i := of_decide_eq_true h
    have : M ≤ (z i).val + a i := of_decide_eq_true (w.trans h)
    omega
  · omega

end Radius
