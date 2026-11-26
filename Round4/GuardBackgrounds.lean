import Round4.BlockCollisions
import Mathlib.Data.List.FinRange

namespace Round4.GuardSampling
open Finset Round4.AffineBlocks
variable {S α : Type} [Fintype S] [DecidableEq α] {m M : Nat} [NeZero M]

omit [Fintype S] in
private theorem site_inj (w : S ↪ Sites M) : Function.Injective (site w) := by
  intro i j e; apply w.injective; apply Subtype.ext; apply ZMod.val_injective M; exact congrArg Fin.val e

omit [Fintype S] in
private theorem site_nonzero (w : S ↪ Sites M) (i : S) : site w i≠0 := by
  intro z
  have eq : (w i).val=0 := ZMod.val_injective M (by simpa [site] using congrArg Fin.val z)
  exact (mem_erase.mp (w i).property).1 eq

omit [DecidableEq α] in
/-- Ordered old names fill the unoccupied sites of the original injection.
The exact filtered list, its first letter, and every guard position are
preserved at once. -/
theorem anchored_background [NeZero m] (w : S ↪ Sites M) (stage : M=m+Fintype.card S)
    (old : Fin m ↪ α) (guard : S ↪ α) (dis : ∀ j i, guard j≠old i)
    (keep : α → Bool) (ko : ∀ i, keep (old i)=true) (kg : ∀ j, keep (guard j)=false) :
    ∃ bg : Fin M ↪ α, bg 0=old 0 ∧ (∀ j, bg (site w j)=guard j) ∧
      (((List.finRange M).map bg).filter keep = (List.finRange m).map old) ∧
      ∀ z, (∃ i, bg i=z) ↔ (∃ i, old i=z) ∨ ∃ j, guard j=z := by
  classical
  let occupied := univ.image (site w)
  have used : occupied.card=Fintype.card S := (card_image_of_injective _ (site_inj w)).trans card_univ
  let free := (List.finRange M).filter (fun i => decide (i∉occupied))
  have good (i : Fin M) : i∈free ↔ i∉occupied := by simp [free,List.mem_finRange]
  have nd : free.Nodup := (List.nodup_finRange M).filter _
  have setEq : free.toFinset = occupiedᶜ := by ext i; simp [good]
  have size : free.length=m := by
    rw [← List.toFinset_card_of_nodup nd,setEq,card_compl,Fintype.card_fin,used]; omega
  let slot (i : Fin m) : Fin M := free[i.val]'(by rw [size]; exact i.isLt)
  have slot_free (i) : slot i∉occupied := (good _).mp (List.getElem_mem _)
  have position (i) : free.idxOf (slot i)=i.val := nd.idxOf_getElem _ _
  have not0 : (0:Fin M)∉occupied := by
    rintro mem; obtain ⟨j,_,eq⟩ := mem_image.mp mem; exact site_nonzero w j eq
  have head : slot 0=0 := by
    have hm := NeZero.pos M
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M≠0)
    have raw : (List.finRange M).head?=some 0 := by
      cases hn; simp [List.finRange_succ]
    obtain ⟨rest,hr⟩ := List.head?_eq_some_iff.mp raw
    dsimp [slot,free]; simp [hr,not0]
  let all : Fin m ⊕ S → Fin M := Sum.elim slot (site w)
  have inj : Function.Injective all := by
    intro u v eq
    cases u with
    | inl i =>
      cases v with
      | inl j => exact congrArg Sum.inl (Fin.ext ((position i).symm.trans ((congrArg (List.idxOf · free) eq).trans (position j))))
      | inr j => exact False.elim (slot_free i (mem_image.mpr ⟨j,mem_univ _,eq.symm⟩))
    | inr j =>
      cases v with
      | inl i => exact False.elim (slot_free i (mem_image.mpr ⟨j,mem_univ _,eq⟩))
      | inr k => exact congrArg Sum.inr (site_inj w eq)
  have onto : Function.Surjective all := by
    intro i; by_cases hit : i∈occupied
    · obtain ⟨j,_,eq⟩ := mem_image.mp hit; exact ⟨.inr j,eq⟩
    · have mem := (good i).mpr hit
      have lt := List.idxOf_lt_length_iff.mpr mem
      exact ⟨.inl ⟨free.idxOf i,by omega⟩,List.getElem_idxOf lt⟩
  let e := Equiv.ofBijective all ⟨inj,onto⟩
  let label := Sum.elim old guard
  have labels : Function.Injective label := by
    intro u v eq
    cases u with
    | inl i =>
      cases v with
      | inl j => exact congrArg Sum.inl (old.injective eq)
      | inr j => exact False.elim (dis j i eq.symm)
    | inr j =>
      cases v with
      | inl i => exact False.elim (dis j i eq)
      | inr i => exact congrArg Sum.inr (guard.injective eq)
  let bg : Fin M ↪ α := e.symm.toEmbedding.trans ⟨label,labels⟩
  have oldAt (i) : bg (slot i)=old i := congrArg label (e.symm_apply_apply (.inl i))
  have guardAt (j) : bg (site w j)=guard j := congrArg label (e.symm_apply_apply (.inr j))
  refine ⟨bg,head ▸ oldAt 0,guardAt,?_,?_⟩
  · have kept (i) : keep (bg i)=decide (i∉occupied) := by
      obtain ⟨j,rfl⟩ := onto i
      cases j with
      | inl i => change keep (bg (slot i))=decide (slot i∉occupied); simp [oldAt,ko,slot_free]
      | inr j => change keep (bg (site w j))=decide (site w j∉occupied); simp [guardAt,kg,occupied]
    rw [List.filter_map]
    have eq : (fun i => keep (bg i)) = fun i => decide (i∉occupied) := funext kept
    change ((List.finRange M).filter (fun i => keep (bg i))).map bg = _
    rw [eq]; change free.map bg = (List.finRange m).map old
    apply List.ext_getElem
    · simp [size]
    · intro i ha hb; simp only [List.getElem_map,List.getElem_finRange]
      exact oldAt ⟨i,by simpa [size] using ha⟩
  · intro z; constructor
    · rintro ⟨i,rfl⟩; obtain ⟨j,rfl⟩ := onto i
      cases j with
      | inl i => exact Or.inl ⟨i,(oldAt i).symm⟩
      | inr j => exact Or.inr ⟨j,(guardAt j).symm⟩
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨slot i,oldAt i⟩
      · exact ⟨site w j,guardAt j⟩

omit [Fintype S] in
/-- Distinct anchored placements represent distinct background circles. -/
theorem placement_of_rotation {w v : S ↪ Sites M} (f g : Fin M ↪ α) (name : S → α)
    (head : f 0=g 0) (first : ∀ i, f (site w i)=name i) (second : ∀ i, g (site v i)=name i)
    (rot : ((List.finRange M).map f).IsRotated ((List.finRange M).map g)) : w=v := by
  have hhead : ((List.finRange M).map f).head?=((List.finRange M).map g).head? := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    subst M; simpa [List.finRange_succ] using head
  have same := CoefficientTwoPrecision.CutExtraction.isRotated_same_head_eq _ _
    ((List.nodup_finRange M).map f.injective) rot hhead
  have equal (x : Fin M) : f x=g x := by
    have atX := congrArg (fun l : List α => l[x.val]?) same
    simpa [List.getElem?_eq_getElem,x.isLt] using atX
  ext i
  have idx := g.injective ((equal _).symm.trans ((first i).trans (second i).symm))
  exact ZMod.val_injective M (congrArg Fin.val idx)

end Round4.GuardSampling
