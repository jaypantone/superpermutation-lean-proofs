import Round4.PrefixVariance

namespace Round4.Catalogue
open Finset
variable {J d : Nat}

/-- An event fixed by the prefix cannot distinguish the labels of sites in
the unexplored tail. Swapping two such sites preserves each of its draws. -/
def TailStable (E : Finset (Fin d → Fin J)) (x : Nat) : Prop :=
  ∀ a b : Fin J, x≤a.val → x≤b.val → ∀ w ∈ E, Equiv.swap a b ∘ w ∈ E

theorem swap_count_before (w : Fin d → Fin J) (a b : Fin J) {x : Nat} (ha : x≤a.val) (hb : x≤b.val) :
    countBelow (Equiv.swap a b ∘ w) x = countBelow w x := by
  apply sum_congr rfl; intro i _
  by_cases ea : w i = a
  · simp [Function.comp_apply,ea,Nat.not_lt.mpr ha,Nat.not_lt.mpr hb]
  by_cases eb : w i = b
  · simp [Function.comp_apply,eb,Nat.not_lt.mpr ha,Nat.not_lt.mpr hb]
  simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ea eb]

private def multiplicity (w : Fin d → Fin J) (t : Fin J) : ℝ := ∑ i, if w i=t then 1 else 0

private theorem prefix_increment (w : Fin d → Fin J) (x T : Nat) (xT : x≤T) :
    countBelow w T-countBelow w x =
      ∑ t ∈ univ.filter (fun t : Fin J => x≤t.val ∧ t.val<T), multiplicity w t := by
  rw [countBelow,countBelow,← sum_sub_distrib]
  unfold multiplicity; rw [sum_comm]
  apply sum_congr rfl; intro i _
  by_cases first : (w i).val<x
  · have early := first.trans_le xT
    simp [first,early,Finset.sum_ite_eq]
  · by_cases more : (w i).val<T
    · have mid := Nat.le_of_not_gt first; simp [first,more,mid,Finset.sum_ite_eq]
    · simp [first,more,Finset.sum_ite_eq]

private theorem tail_equal {E : Finset (Fin d → Fin J)} {x : Nat} (st : TailStable E x)
    (a b : Fin J) (ha : x≤a.val) (hb : x≤b.val) :
    ∑ w∈E, multiplicity w a = ∑ w∈E, multiplicity w b := by
  classical
  let flip (w : Fin d → Fin J) := Equiv.swap a b ∘ w
  have inv (w) : flip (flip w)=w := by funext i; simp [flip]
  have equal : E.image flip = E := by
    ext w; constructor
    · rintro m; obtain ⟨v,hv,rfl⟩ := mem_image.mp m; exact st a b ha hb v hv
    · intro hw; exact mem_image.mpr ⟨flip w,st a b ha hb w hw,inv w⟩
  calc
    _ = ∑ w∈E, multiplicity (flip w) b := by
      apply sum_congr rfl; intro w _
      apply sum_congr rfl; intro i _
      simp [flip,Equiv.swap_apply_eq_iff]
    _ = ∑ w∈E.image flip, multiplicity w b := by
      rw [sum_image]; intro a _ b _ h; exact (inv a).symm.trans ((congrArg flip h).trans (inv b))
    _ = _ := by rw [equal]

/-- Given the entire history through x, a later centered prefix has
mean (J−T)/(J−x) times the centered prefix at x. The equation is stated
as a finite sum and applies to all events determined by that history. -/
theorem prefix_bridge {E : Finset (Fin d → Fin J)} {x T : Nat} (xT : x≤T) (TJ : T≤J)
    (xJ : x<J) (stable : TailStable E x) :
    ((J:ℝ)-x)*(∑ w∈E, centered w T) = ((J:ℝ)-T)*(∑ w∈E, centered w x) := by
  let a : Fin J := ⟨x,xJ⟩
  let c := ∑ w∈E, multiplicity w a
  let B (y : Nat) := ∑ w∈E, countBelow w y
  have growth (y : Nat) (xy : x≤y) (yJ : y≤J) : B y - B x = ((y:ℝ)-x)*c := by
    dsimp only [B]; rw [← sum_sub_distrib]
    simp_rw [prefix_increment _ _ _ xy]
    rw [sum_comm]
    calc
      _ = ∑ _t ∈ univ.filter (fun t : Fin J => x≤t.val ∧ t.val<y), c := by
        apply sum_congr rfl; intro t ht
        exact tail_equal stable t a (mem_filter.mp ht).2.1 le_rfl
      _ = _ := by rw [sum_const,interval_count _ _ yJ,nsmul_eq_mul,Nat.cast_sub xy]
  have final : B J = E.card*(d:ℝ) := by
    dsimp [B,countBelow]; simp [nsmul_eq_mul]
  have atT := growth T xT TJ
  have atJ := growth J xJ.le le_rfl
  rw [final] at atJ
  have center (y : Nat) : (∑ w∈E, centered w y)=B y - E.card*(d*((y:ℝ)/J)) := by
    simp [centered,B,sum_sub_distrib,nsmul_eq_mul]
  rw [center,center]
  have jp : (J:ℝ) ≠ 0 := by exact_mod_cast (show J≠0 by omega)
  field_simp
  linear_combination (J:ℝ)*((J:ℝ)-x)*atT - (J:ℝ)*((T:ℝ)-x)*atJ

end Round4.Catalogue
