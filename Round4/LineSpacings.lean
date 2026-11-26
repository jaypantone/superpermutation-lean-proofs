import Round4.TruncatedDraws
import Round4.SortedPopulation

namespace Round4.Catalogue
open Finset
variable {M d : Nat} [NeZero M]

/-- The boundary points 0 and J cut the truncated line. Every interval
longer than s between them has a sampled point strictly in its interior. -/
def LineMesh (J s : Nat) (w : Fin d → ZMod M) : Prop :=
  ∀ x y : Nat, y ≤ J → x+s < y → ∃ i, x < (w i).val ∧ (w i).val < y

omit [NeZero M] in
private theorem gap_witness {J s : Nat} {w : Fin d → ZMod M} (bad : ¬LineMesh J s w) :
    ∃ a, (a=0 ∨ ∃ i, (w i).val=a) ∧ a+s<J ∧ ∀ i, ¬(a < (w i).val ∧ (w i).val ≤ a+s) := by
  classical
  simp only [LineMesh,not_forall] at bad
  obtain ⟨x,y,bad⟩ := bad
  obtain ⟨yJ,xy,empty⟩ : y≤J ∧ x+s<y ∧ ¬∃ i, x<(w i).val ∧ (w i).val<y := by tauto
  let acts := (univ.image (fun i => (w i).val)).filter (· ≤ x)
  let pri := insert 0 acts
  have hne : pri.Nonempty := ⟨0,mem_insert_self ..⟩
  let a := pri.max' hne
  have mem : a ∈ pri := max'_mem ..
  have splitA : a=0 ∨ ∃ i, (w i).val=a := by
    rcases mem_insert.mp mem with e|m
    · exact Or.inl e
    · obtain ⟨i,_,h⟩ := mem_image.mp (mem_filter.mp m).1; exact Or.inr ⟨i,h⟩
  have ax : a≤x := by
    rcases mem_insert.mp mem with e|m
    · omega
    · exact (mem_filter.mp m).2
  refine ⟨a,splitA,by omega,?_⟩
  rintro i ⟨lo,hi⟩
  by_cases le : (w i).val ≤ x
  · have pm : (w i).val ∈ pri := mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,le⟩)
    have := le_max' pri _ pm; omega
  · exact empty ⟨i,by omega,by omega⟩

private def allowedGap (M J s a : Nat) : Finset (ZMod M) :=
  truncatedSites M J \ (Ico (a+1) (a+s+1)).image (Nat.cast : Nat → ZMod M)

omit [NeZero M] in
private theorem allowed_gap_card {J s a : Nat} (hJ : J ≤ M) (inside : a+s<J) :
    (allowedGap M J s a).card = J-s := by
  let H := (Ico (a+1) (a+s+1)).image (Nat.cast : Nat → ZMod M)
  have sub : H ⊆ truncatedSites M J := by
    apply image_subset_image; intro n hn; exact mem_range.mpr (by have := (mem_Ico.mp hn).2; omega)
  have ch : H.card = s := by
    rw [card_image_of_injOn,Nat.card_Ico]
    · omega
    · intro u hu v hv e
      have a1 := (mem_Ico.mp hu).2; have b1 := (mem_Ico.mp hv).2
      have eq := congrArg ZMod.val e
      simpa [ZMod.val_natCast_of_lt (show u<M by omega),ZMod.val_natCast_of_lt (show v<M by omega)] using eq
  rw [allowedGap,card_sdiff_of_subset sub,truncated_card J hJ,ch]

omit [NeZero M] in
private theorem mem_allowed_gap {J s a : Nat} (hJ : J ≤ M) (inside : a+s<J)
    (v : ZMod M) (hv : v ∈ truncatedSites M J) (avoid : ¬(a<v.val ∧ v.val≤a+s)) :
    v ∈ allowedGap M J s a := by
  refine mem_sdiff.mpr ⟨hv,?_⟩
  rintro hm
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
  obtain ⟨lo,hi⟩ := mem_Ico.mp hu
  rw [ZMod.val_natCast_of_lt (show u<M by omega)] at avoid
  omega

attribute [local instance 10] Classical.propDecidable

/-- Count all long line gaps in the actual iid draws. A long gap begins
at the boundary or at a sampled site. For the latter there are J choices
for that site and J−s choices for each of the remaining coordinates. -/
theorem line_spacing_loss (J s : Nat) (hJ : J ≤ M) (hs : s < J) :
    ((truncatedDraws M J (d+1)).filter fun w => ¬LineMesh J s w).card ≤
      (J-s)^(d+1) + (d+1)*J*(J-s)^d := by
  classical
  let initial := Fintype.piFinset (fun _ : Fin (d+1) => allowedGap M J s 0)
  let active := (range J).filter (fun a => a+s<J)
  let fixed (i : Fin (d+1)) (a : Nat) := Fintype.piFinset fun j : Fin (d+1) =>
    if j=i then {(a : ZMod M)} else allowedGap M J s a
  let after (i : Fin (d+1)) := active.biUnion (fixed i)
  have cover : ((truncatedDraws M J (d+1)).filter fun w => ¬LineMesh J s w) ⊆ initial ∪ univ.biUnion after := by
    intro w hw
    obtain ⟨wd,bad⟩ := mem_filter.mp hw
    obtain ⟨a,head,inside,avoid⟩ := gap_witness bad
    have all (i) := mem_allowed_gap hJ inside (w i) (Fintype.mem_piFinset.mp wd i) (avoid i)
    rcases head with rfl|⟨i,ia⟩
    · exact mem_union_left _ (Fintype.mem_piFinset.mpr all)
    · apply mem_union_right; apply mem_biUnion.mpr
      refine ⟨i,mem_univ _,mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),inside⟩,?_⟩⟩
      apply Fintype.mem_piFinset.mpr; intro j
      by_cases e : j=i
      · subst j; simpa [ia] using (ZMod.natCast_zmod_val (w i)).symm
      · simpa [e] using all j
  have initialSize : initial.card = (J-s)^(d+1) := by
    simp [initial,Fintype.card_piFinset,allowed_gap_card hJ (show 0+s<J by omega)]
  have fixedSize (i : Fin (d+1)) (a : Nat) (ha : a∈active) : (fixed i a).card = (J-s)^d := by
    simp only [fixed,Fintype.card_piFinset]
    rw [i.prod_univ_succAbove]
    have count := allowed_gap_card (M := M) hJ (mem_filter.mp ha).2
    simp [Fin.succAbove_ne,count]
  have afterSize (i : Fin (d+1)) (_ : i ∈ univ) : (after i).card ≤ J*(J-s)^d := by
    apply (card_biUnion_le_card_mul active (fixed i) _ (fun a ha => (fixedSize i a ha).le)).trans
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans (card_range J).le)
  have cap := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul univ after _ afterSize) initial.card))
  simpa [initialSize,Nat.mul_assoc] using cap

omit [NeZero M] in
/-- Subdivision by the dependent site preserves maximum line spacing, and
a hit in the terminal band gives the upper bound on the circular wrap. -/
theorem sorted_gaps_of_mesh {J h s : Nat} {w : Fin d → ZMod M} {q : Shape (d+1) M}
    {π} (spells : Spells w q π) (sorted : StrictMono q) (cut : J=M-h)
    (inside : ∀ i, (completeSample w i).val < J) (near : ∃ i, J-h ≤ (w i).val)
    (mesh : LineMesh J s w) :
    h ≤ M-(q (Fin.last (d+1))).val ∧ M-(q (Fin.last (d+1))).val ≤ 2*h ∧
      ∀ i : Fin (d+1), (q i.succ).val-(q i.castSucc).val ≤ s := by
  have spellVal (i) : (q (π i).succ).val = (completeSample w i).val := by
    have e := congrArg ZMod.val (spells i); simpa [ZMod.val_natCast_of_lt (q _).isLt] using e
  have cap (i : Fin (d+1)) : (q i.succ).val < J := by
    obtain ⟨j,rfl⟩ := π.surjective i; rw [spellVal]; exact inside j
  have actual (i : Fin d) : (q (π i.castSucc).succ).val = (w i).val := by simp [spellVal,completeSample]
  have lastCap := cap (Fin.last d)
  have lastId : (Fin.last d).succ = Fin.last (d+1) := rfl
  rw [lastId] at lastCap
  obtain ⟨t,ht⟩ := near
  have le : (q (π t.castSucc).succ).val ≤ (q (Fin.last (d+1))).val := sorted.monotone (Fin.le_last _)
  rw [actual] at le
  refine ⟨by omega,by omega,?_⟩
  intro i; by_contra! long
  obtain ⟨j,left,right⟩ := mesh _ _ (cap i).le (by omega : (q i.castSucc).val+s < (q i.succ).val)
  rw [← actual j] at left right
  have il : i.castSucc < (π j.castSucc).succ := sorted.lt_iff_lt.mp left
  have ir : (π j.castSucc).succ < i.succ := sorted.lt_iff_lt.mp right
  change i.val < (π j.castSucc).val+1 at il
  change (π j.castSucc).val+1 < i.val+1 at ir
  omega

end Round4.Catalogue
