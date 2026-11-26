import Round4.LiteralScreen
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.CardEmbedding

namespace Round4.GuardSampling
open Finset
variable {S : Type} [Fintype S] {d M : Nat} [NeZero M]

/-- Select the fixed ordinary guards of one mobile/mark choice. All
remaining names, including the mark, get independent outside indices. -/
theorem split_names (ordinary : Fin (d+1) ↪ S) (marked : S)
    (apart : marked ∉ Set.range ordinary) :
    ∃ (e : Fin (Fintype.card S-(d+1)) ⊕ Fin (d+1) ≃ S) (a : Fin (Fintype.card S-(d+1))),
      e (.inl a)=marked ∧ ∀ j, e (.inr j)=ordinary j := by
  classical
  let T := Set.range ordinary
  have cardT : Fintype.card T=d+1 :=
    (Fintype.card_congr (Equiv.ofInjective ordinary ordinary.injective)).symm.trans (Fintype.card_fin _)
  let outside := Fintype.equivFinOfCardEq ((Fintype.card_compl_set T).trans (by rw [cardT]))
  let e := ((Equiv.sumCongr (Equiv.ofInjective ordinary ordinary.injective) outside.symm).trans
    (Equiv.Set.sumCompl T))
  let a := outside ⟨marked,apart⟩
  refine ⟨(Equiv.sumComm ..).trans e,a,?_,fun _ => rfl⟩
  change (outside.symm (outside ⟨marked,apart⟩)).val=marked
  rw [outside.symm_apply_apply]

/-- The mobile and the mark determine an ordering of the remaining
indices up to permutation. This permutation never enters the union count. -/
theorem roles_without_mobile_mark (e : Option (Fin (d+2)) ≃ Fin (d+3)) :
    ∃ (v : Fin (d+2)) (ord : Equiv.Perm (Fin (d+1))),
      (e none).succAbove v = e (some 0) ∧
      ∀ j, (e none).succAbove (v.succAbove (ord j))=e (some j.succ) := by
  have tail (i : Fin (d+2)) : ∃ t, (e none).succAbove t=e (some i) :=
    Fin.exists_succAbove_eq (fun h => Option.some_ne_none i (e.injective h))
  choose f hf using tail
  have inj : Function.Injective f := by
    intro i j eq
    exact Option.some.inj (e.injective ((hf i).symm.trans ((congrArg _ eq).trans (hf j))))
  have rest (j : Fin (d+1)) : ∃ t, (f 0).succAbove t=f j.succ :=
    Fin.exists_succAbove_eq (fun h => Fin.succ_ne_zero j (inj h))
  choose g hg using rest
  have gi : Function.Injective g := by
    intro i j eq
    exact Fin.succ_injective _ (inj ((hg i).symm.trans ((congrArg _ eq).trans (hg j))))
  let ord := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp gi)
  exact ⟨f 0,ord,hf 0,fun j => (congrArg _ (hg j)).trans (hf j.succ)⟩

end Round4.GuardSampling
