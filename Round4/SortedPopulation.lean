import Round4.RawExceptions
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Fintype.Perm

namespace Round4.Catalogue
open Finset
variable {M free : Nat} [NeZero M]

/-- A labelled zero-sum presentation of one actual sorted and anchored
shape. The permutation gives the sorted rank of each original label. -/
def Spells (w : Fin free → ZMod M) (q : Shape (free+1) M) (π : Equiv.Perm (Fin (free+1))) : Prop :=
  ∀ i, ((q (π i).succ).val : ZMod M) = completeSample w i

theorem sorted_sample (w : Fin free → ZMod M) (inj : Function.Injective (completeSample w))
    (noMark : ∀ i, completeSample w i ≠ 0) :
    ∃ (q : Shape (free+1) M) (π : Equiv.Perm (Fin (free+1))),
      StrictMono q ∧ q 0 = 0 ∧ (∑ i, ((q i).val : ZMod M)) = 0 ∧ Spells w q π := by
  classical
  let val (i : Fin (free+1)) : Fin M := ⟨(completeSample w i).val,(completeSample w i).val_lt⟩
  have vi : Function.Injective val := fun a b e => inj (ZMod.val_injective M (congrArg Fin.val e))
  let S := univ.image val
  have size : S.card = free+1 := by simp [S,card_image_of_injective _ vi]
  let labels : Fin (free+1) → S := fun i => ⟨val i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective labels := by
    refine ⟨fun a b e => vi (congrArg Subtype.val e),?_⟩
    intro x; obtain ⟨i,_,e⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext e⟩
  let π := (Equiv.ofBijective labels bij).trans (S.orderIsoOfFin size).toEquiv.symm
  let q : Shape (free+1) M := Fin.cons 0 (S.orderEmbOfFin size)
  have positive (i : Fin (free+1)) : (0 : Fin M) < S.orderEmbOfFin size i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (S.orderEmbOfFin_mem size i)
    rw [← hj]; apply Fin.pos_iff_ne_zero.mpr
    intro h; apply noMark j; apply ZMod.val_injective M
    simpa only [val,Fin.val_zero,ZMod.val_zero] using congrArg Fin.val h
  have spelled : Spells w q π := by
    intro i
    have id : S.orderEmbOfFin size (π i) = val i := congrArg Subtype.val
      ((S.orderIsoOfFin size).apply_symm_apply (labels i))
    simp [q,id,val]
  refine ⟨q,π,Fin.strictMono_cons.mpr ⟨positive,(S.orderEmbOfFin size).strictMono⟩,rfl,?_,spelled⟩
  rw [Fin.sum_univ_succ]
  change ((0:Fin M).val : ZMod M) + _ = 0
  simp only [Fin.val_zero,Nat.cast_zero,zero_add]
  calc
    _ = ∑ i, ((q (π i).succ).val : ZMod M) := (Equiv.sum_comp π (fun j => ((q j.succ).val : ZMod M))).symm
    _ = ∑ i, completeSample w i := sum_congr rfl (fun i _ => spelled i)
    _ = 0 := completeSample_sum w

omit [NeZero M] in
/-- Sorting and anchoring cost at most (free+1)! presentations per raw shape.
The statement accepts any family of shapes that contains the successful
presentations, so it applies to all the paper's simultaneous tests. -/
theorem sorted_population_count (good : Finset (Fin free → ZMod M)) (raw : Finset (Shape (free+1) M))
    (success : ∀ w ∈ good, ∃ q ∈ raw, ∃ π, Spells w q π) :
    good.card ≤ raw.card * (free+1).factorial := by
  classical
  have supply (w : good) := success w w.property
  choose q mq π spelled using supply
  let code (w : good) : raw × Equiv.Perm (Fin (free+1)) := (⟨q w,mq w⟩,π w)
  have decode : Function.Injective code := by
    intro w v e
    have eq : q w = q v := congrArg (fun s => s.1.val) e
    have perm : π w = π v := congrArg Prod.snd e
    apply Subtype.ext; funext i
    have a := spelled w i.castSucc; have b := spelled v i.castSucc
    rw [eq,perm] at a
    simpa [completeSample] using a.symm.trans b
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective code decode

end Round4.Catalogue
