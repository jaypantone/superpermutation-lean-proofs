import Round4.LocalHits
import Round4.ConditionalScreens

namespace Round4.GuardPatterns
open Finset Real Round4.Catalogue Round4.GuardSampling Round4.AffineBlocks
variable {S O J : Type} [Fintype S] [Fintype O] [Fintype J] [DecidableEq J]
variable {M m r h d cutoff T s : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- For fixed mobile, mark, slot and window, integrate a private unit
tester together with the empty arc on s other preselected private names.
The conditioning set may encode arbitrary events on all other names. -/
theorem choice_probability (scale : SampleScale r M d h cutoff) (st : M=m+Fintype.card S) (mp : 0<m)
    (enough : d≤s+allowanceLoss r+1) (wide : (r:ℝ)*(4*r+2*T+Fintype.card S+2)/M≤0.25)
    (q : Shape (d+1) M) (t : ZMod M) (j : Fin (d+2)) (c : Choice J) (few : Fintype.card J≤d+2)
    (names : J ↪ S) (selected : Fin (s+1) ↪ J) (part : O ⊕ Fin (s+1) ≃ S)
    (lab : ∀ i, part (.inr i)=names (selected i))
    (ordinary : ∀ i, selected i≠c.mobile ∧ c.mark≠some (selected i))
    (Ω₀ : Finset (S ↪ Sites M))
    (respects : ∀ w∈Ω₀, ∀ w' : S ↪ Sites M, (∀ i, w (part (.inl i))=w' (part (.inl i))) → w'∈Ω₀) :
    let E := Ω₀.filter (fun w => LocalHit q (fun l => site w (names l)) j c t h r T)
    (m:ℝ)*E.card ≤ (2*(testerRadius d T (timeCoeff (d+2) c):ℝ)+1)/r*Ω₀.card := by
  classical
  intro E
  let u := selected (Fin.last s)
  let B := testerRadius d T (timeCoeff (d+2) c)
  let split := (Equiv.embeddingCongr part.symm (Equiv.refl (Sites M))).trans (splitGuards (Sites M) O (Fin (s+1)))
  let restore (o : O ↪ Sites M) (v : Fin s → ZMod M) (a : S) : ZMod M :=
    Sum.elim (fun i => (o i).val) (Fin.lastCases (0:ZMod M) v) (part.symm a)
  let xy (o : O ↪ Sites M) (v : Fin s → ZMod M) (l : J) : Fin M :=
    ⟨(restore o v (names l)).val,(restore o v (names l)).val_lt⟩
  let mark (o : O ↪ Sites M) := c.mark.elim (((q j).val:ZMod M)+t-(T:ZMod M))
    (fun x => restore o (fun _ => 0) (names x))
  let offset (o : O ↪ Sites M) (v : Fin s → ZMod M) := testerOffset q (xy o v) j c t u
  have price := conditional_screen scale st mp enough wide B part Ω₀ respects mark offset
  apply le_trans _ price
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr; apply card_le_card
  intro w hw
  obtain ⟨hw₀,localHit⟩ := mem_filter.mp hw
  apply mem_filter.mpr; refine ⟨hw₀,?_⟩
  let o := (split w).1
  let draw := (split w).2
  let v := privateSites draw
  let y (l) := site w (names l)
  have outside (i : O) : o i=w (part (.inl i)) := rfl
  have inside (i : Fin (s+1)) : (draw i).val=(w (part (.inr i))).val := rfl
  have static (l : J) (ne : l≠u) : xy o v l=y l := by
    obtain ⟨p,eq⟩ := part.surjective (names l)
    apply Fin.ext
    change (restore o v (names l)).val=(w (names l)).val.val
    rw [← eq]; simp only [restore,part.symm_apply_apply]
    cases p with
    | inl i => rfl
    | inr i =>
      refine Fin.lastCases (motive := fun i => part (.inr i)=names l →
        ((Fin.lastCases (motive := fun _ : Fin (s+1) => ZMod M) (0:ZMod M) v i).val=(w (part (.inr i))).val.val)) ?_ (fun a _ => ?_) i eq
      · intro z; exact False.elim (ne (names.injective (z.symm.trans (lab _))))
      · simp only [Fin.lastCases_castSucc]; rfl
  have marked : mark o=c.mark.elim (((q j).val:ZMod M)+t-(T:ZMod M)) (fun l => ((y l).val:ZMod M)) := by
    cases e : c.mark with
    | none => simp [mark,e]
    | some x =>
      have found : ∃ i : O, part (.inl i)=names x := by
        obtain ⟨p,hp⟩ := part.surjective (names x)
        cases p with
        | inl i => exact ⟨i,hp⟩
        | inr i => exact False.elim ((ordinary i).2 (e.trans (congrArg some (names.injective (hp.symm.trans (lab i))))))
      obtain ⟨i,idx⟩ := found
      simp only [mark,e,Option.elim_some,y,AffineBlocks.site,ZMod.natCast_zmod_val,restore,← idx,part.symm_apply_apply]; rfl
  have actual (i) : ((y (selected i)).val:ZMod M)=(draw i).val := by
    dsimp only [y,AffineBlocks.site]; rw [ZMod.natCast_zmod_val,inside,lab]
  change draw∈screened (available (Sites M) o) (precedingArc (mark o) (h-4*r-2*T)) B (offset o)
  apply mem_filter.mpr; refine ⟨mem_univ _,fun i => ?_,?_⟩
  · rw [marked]; change (draw i.castSucc).val ∉ _
    rw [← actual]; exact localHit.2 _ (ordinary _).1 (ordinary _).2
  · have unit : entry (d+2) c u=1 := by
      have z := ordinary (Fin.last s); simp only [entry,u,ite_eq_right z.1,ite_eq_right z.2,sub_zero]
    have gate := local_tester q y j c t few u unit localHit
    change ((y u).val:ZMod M)+testerOffset q y j c t u∈signedBox M B at gate
    change (draw (Fin.last s)).val+testerOffset q (xy o v) j c t u∈signedBox M B
    rw [offset_congr q (xy o v) y j c t u static,← actual]; exact gate

end Round4.GuardPatterns
