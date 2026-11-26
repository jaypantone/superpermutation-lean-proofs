import Round4.TracePhases

namespace Round4.RendererRanks
open Round4.Catalogue CoefficientTwoPrecision
open FiniteRoles PhysicalJointStates BatchSafety RobustSafety RobustMatching ActualCyclicMatching
open OriginTransport BatchPrefixes LiteralSchedule TargetTrace PositiveSchedule MacroCatalogue
open SuperpermutationUpperBound
variable {α C : Type} [DecidableEq α] {M d r h : Nat} [NeZero M]

/-- The same actual emitted row determines its named role assignment,
absolute batch, proper sweep, old-anchored frame and exact mobile gap. -/
theorem traced_frame (background : Fin M ↪ α) (embed : C ↪ α) (apart : ∀ c i, embed c≠background i)
    (assignment : FiniteRoles.Role (d+2) ≃ C) (q : Shape (d+1) M) (raw : RawGeometry r h q)
    (origin : Fin M) (p : List Macro) (proper : .parking true∉p)
    (gap : Nat) (sweeps : List Nat) (finalGap : Nat)
    (tr : Trace (NeZero.pos M) (shiftedBackground background origin) (FiniteProgram.word (d+2) p)
      (fun l => embed (lift assignment l)) (fun i => q i.rev) gap sweeps finalGap)
    (sat : α) (row : Row α) (occurs : row∈scheduleRows sat sweeps
      (renderedBase (shiftedBackground background origin) (fun l => embed (lift assignment l)) (fun i => q i.rev) gap)) :
    ∃ n<(FiniteProgram.word (d+2) p).length, ∃ F : Frame α d M,
      F.literal=row.base ∧ F.bg=background ∧ F.shape=q ∧
      F.shift=(origin.val:ZMod M)+(n/(d+2):Nat) ∧ SweepMask F.phase ∧
      (∀ i, F.phase i=prefixPhases (FiniteProgram.batches (d+2) p) n i.rev) ∧
      ∀ l, F.label l=embed (((reverseRoles (d+2)).trans
        (FiniteRoles.execute ((FiniteProgram.word (d+2) p).take n) assignment)) l) := by
  let word := FiniteProgram.word (d+2) p
  let batches := FiniteProgram.batches (d+2) p
  obtain ⟨pre,target,tail,g,split,base⟩ := canonical_row_prefix (NeZero.pos M) background origin word
    (fun l => embed (lift assignment l)) (fun i => q i.rev) gap sweeps finalGap tr sat row occurs
  let n := pre.length
  have len : n<word.length := by dsimp [n]; rw [split,List.length_append,List.length_cons]; omega
  have take : word.take n=pre := by dsimp [n]; rw [split,List.take_left]
  let engineCuts := fun i => executeCuts (NeZero.pos M) pre (fun i => q i.rev) i+origin
  let roles := (reverseRoles (d+2)).trans (FiniteRoles.execute (word.take n) assignment)
  let shift : ZMod M := (origin.val:ZMod M)+(n/(d+2):Nat)
  let phases := fun i : Fin (d+2) => prefixPhases batches n i.rev
  let F : Frame α d M := ⟨background,roles.toEmbedding.trans embed,fun l => apart (roles l),q,shift,phases,g⟩
  have rep (i : Fin (d+2)) : F.cuts i=engineCuts i.rev := by
    have hc := canonical_prefix_time (NeZero.pos M) (by omega : 0<d+2) origin batches
      (FiniteProgram.batches_orders _ _) n len.le (fun i => q i.rev) i.rev
    change cutValue (executeCuts _ (word.take n) _ i.rev+origin)=_ at hc
    rw [take] at hc; apply cutValue_injective
    rw [show cutValue (F.cuts i)=(q i).val+shift+(phases i).toNat from F.cuts_value i]
    simpa only [engineCuts,Fin.rev_rev,perturbed,cutValue,phases,shift,
      show ∀ b : Bool, (bit b:ZMod M)=(b.toNat:ZMod M) from fun b => by cases b <;> simp [bit]] using hc.symm
  have inject : Function.Injective engineCuts := by
    intro i j eq; apply Fin.rev_injective; apply F.cuts_injective raw
    simpa only [rep,Fin.rev_rev] using eq
  refine ⟨n,len,F,?_,rfl,rfl,rfl,trace_sweep p proper n len,fun _ => rfl,fun _ => rfl⟩
  rw [base,ActualPrefix.rendered_execute_eq]
  have reverse := CanonicalRowState.base_reverse background embed (FiniteRoles.execute pre assignment) engineCuts inject g
  change ActualMatching.base background embed roles F.cuts g=_
  rw [funext rep]; dsimp [roles]; rw [take,reverse]

end Round4.RendererRanks

