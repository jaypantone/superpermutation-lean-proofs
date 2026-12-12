import Radius.SeedMotion

/-! Expanding the seed set by a linear factor before drawing the tint. -/
namespace Radius
open Round4.Catalogue Finset Real
variable {d r M h : ℕ} [NeZero M] {q v : Shape (d+1) M}
attribute [local instance 10] Classical.propDecidable

private theorem moved_balance (raw : SeedGeometry r h q) (step : Nudge q v) (bal : SeedBalance r q) :
    BalancedShape r v := by
  intro x xm
  let F (i : Fin (d+2)) : ℝ :=
    (if (q i).val<x then (1:ℝ) else 0) - (if (v i).val<x then (1:ℝ) else 0)
  have bit (i) : F i = 0 ∨ (F i = 1 ∧ (q i).val+1=x) := by
    have c := step.small i
    dsimp [F]; split_ifs <;> norm_num <;> omega
  have small : |∑ i, F i| ≤ 1 := by
    by_cases existsHit : ∃ i, F i ≠ 0
    · obtain ⟨i,hi⟩ := existsHit
      obtain ⟨one,eq⟩ := (bit i).resolve_left hi
      rw [sum_eq_single i _ (by simp),one,abs_one]
      intro j _ ne
      rcases bit j with e|⟨_,xj⟩
      · exact e
      exact False.elim (ne (raw.sorted.injective (Fin.ext (by omega))))
    · push Not at existsHit
      simp [existsHit]
  unfold F at small
  rw [sum_sub_distrib] at small
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp small).1,(abs_le.mp small).2,
    (abs_le.mp (bal x xm)).1,(abs_le.mp (bal x xm)).2])

abbrev Labels (d : ℕ) := Fin ((d+1)/8)

def raised (j : Labels d) : Finset (Fin (d+2)) :=
  univ.image fun t : Fin j.val => (⟨t.val+1,by have cj : j.val<(d+1)/8 := j.isLt; omega⟩ : Fin (d+2))

theorem raised_count (j : Labels d) : (raised j).card = j.val := by
  rw [raised,card_image_of_injective,card_univ,Fintype.card_fin]
  intro t u e
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val e))

def shifted (q : Shape (d+1) M) (j : Labels d) (i : Fin (d+2)) : Fin M :=
  if e : (q i).val+(if i ∈ raised j then 1 else 0) < M
  then ⟨_,e⟩ else q i

private theorem shifted_val (raw : SeedGeometry r h q) (roles : d+3=r) (j : Labels d) (i) :
    (shifted q j i).val = (q i).val + (if i ∈ raised j then 1 else 0) := by
  have endpt : (q i).val+1 < M := by
    by_cases z : i = 0
    · subst i; rw [raw.anchor,Fin.val_zero]
      obtain ⟨_,_,g⟩ := raw.margins 0
      omega
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero z
    obtain ⟨_,_,g⟩ := raw.margins k
    omega
  have ok : (q i).val+(if i ∈ raised j then 1 else 0)<M := by split <;> omega
  rw [shifted,dite_eq_left ok]

private theorem shifted_mass (raw : SeedGeometry r h q) (roles : d+3=r) (j : Labels d) :
    bias (shifted q j) = j.val := by
  have hM : j.val<M := by
    obtain ⟨_,_,g⟩ := raw.margins 0
    have cj : j.val < (d+1)/8 := j.isLt
    have u := raw.smallGaps 0
    have z : (q (0 : Fin (d+1)).castSucc).val < (q (0 : Fin (d+1)).succ).val := raw.sorted Fin.castSucc_lt_succ
    have := raw.wrapRange.1
    omega
  have add : (∑ i, ((shifted q j i).val:ZMod M)) = (j.val:ZMod M) := by
    simp only [shifted_val raw roles,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      sum_add_distrib,raw.sum,zero_add,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,mul_one,raised_count]
  rw [bias,add,ZMod.val_natCast_of_lt hM]

private theorem shifted_nudge (raw : SeedGeometry r h q) (roles : d+3=r) (j : Labels d) :
    Nudge q (shifted q j) := by
  have cj : j.val<(d+1)/8 := j.isLt
  have absent (i : Fin (d+2)) (out : i=0 ∨ i=Fin.last (d+1)) : i ∉ raised j := by
    intro hit
    obtain ⟨t,_,e⟩ := mem_image.mp hit
    have ord : t.val+1=i.val := congrArg Fin.val e
    rcases out with rfl|rfl <;> simp only [Fin.val_zero,Fin.val_last] at ord <;> omega
  constructor
  · exact Fin.ext (by rw [shifted_val raw roles,ite_eq_right (absent _ (.inl rfl)),Nat.add_zero])
  · exact Fin.ext (by rw [shifted_val raw roles,ite_eq_right (absent _ (.inr rfl)),Nat.add_zero])
  · intro i
    rw [shifted_val raw roles]; split <;> omega
  · rw [shifted_mass raw roles]; omega

/-- The unshifted sampling argument loses a factor r to normalization.
Expansion recovers that factor before the independent tint test. -/
theorem expanded (roles : d+3=r) (hr : 4096 ≤ r)
    (seeds : Finset (Shape (d+1) M)) (ok : ∀ q∈seeds, SeedGeometry r h q ∧ SeedBalance r q)
    (mass : M^d ≤ 7*r*(d+1).factorial*seeds.card) :
    ∃ stock : Finset (Shape (d+1) M),
      (∀ v∈stock, RawGeometry r h v ∧ BalancedShape r v) ∧
      M^d ≤ 112*(d+1).factorial*stock.card := by
  let E := seeds ×ˢ (univ : Finset (Labels d))
  let F (p : Shape (d+1) M × Labels d) := shifted p.1 p.2
  have inj : Set.InjOn F ↑E := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
    have ra := (ok a (mem_product.mp ha).1).1
    have rb := (ok b (mem_product.mp hb).1).1
    change shifted a i = shifted b j at eq
    have same : i=j := Fin.ext (by
      have m := (shifted_mass ra roles i).symm.trans ((congrArg bias eq).trans (shifted_mass rb roles j))
      omega)
    subst j
    have sameQ : a=b := by
      funext k; apply Fin.ext
      have l := congrArg Fin.val (congrFun eq k)
      rw [shifted_val ra roles,shifted_val rb roles] at l
      omega
    rw [sameQ]
  refine ⟨E.image F,?_,mass.trans ?_⟩
  · intro v hv
    obtain ⟨⟨q,j⟩,mem,rfl⟩ := mem_image.mp hv
    obtain ⟨raw,bal⟩ := ok q (mem_product.mp mem).1
    have step := shifted_nudge raw roles j
    exact ⟨moved_raw raw roles step,moved_balance raw step bal⟩
  · rw [card_image_of_injOn inj]
    simp only [E,card_product,card_univ,Labels,Fintype.card_fin]
    have le : r≤16*((d+1)/8) := by omega
    calc
      _ ≤ 7*(16*((d+1)/8))*(d+1).factorial*seeds.card := by gcongr
      _ = _ := by ring

end Radius
