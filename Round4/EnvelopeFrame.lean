import Round4.RendererRanks
import Round4.LiteralContour

namespace Round4.RendererRanks
open Round4.Catalogue CoefficientTwoPrecision
open FiniteRoles PhysicalJointStates SourceAlphabet
variable {M d r h : Nat} [NeZero M] {Control α : Type} [DecidableEq α]

/-- Every literal envelope row has the rank renderer as an exact list,
with the same anchored background and a bijection onto its active controls. -/
theorem frame_of_envelope (bg : Fin M ↪ α) (embed : Control ↪ α)
    (disjoint : ∀ c i, embed c ≠ bg i) (assignment : Role (d+2) ≃ Control)
    (q : Shape (d+1) M) (raw : RawGeometry r h q) (source : List α)
    (mem : LiteralEnvelope.Envelope bg (fun p => embed (lift assignment p)) (fun j => q j.rev) source) :
    ∃ (F : Frame α d M) (roles : Role (d+2) ≃ Control),
      F.literal=source ∧ F.bg=bg ∧ F.shape=q ∧ ∀ j, F.label j=embed (roles j) := by
  let rev := reverseRoles (d+2)
  let assigned (i) := embed (assignment i)
  have labels : (fun p => assigned (lift (rev.trans rev.symm) p)) =
      (fun p => embed (lift assignment p)) := by
    funext p
    cases p with
    | none => simp [assigned,lift]
    | some n => by_cases hn : n<d+2 <;> simp [assigned,lift,hn]
  have native : LiteralEnvelope.Envelope bg (fun p => assigned (lift (rev.trans rev.symm) p))
      (fun j => q j.rev) source := labels ▸ mem
  obtain ⟨idx,shift,gap,eq⟩ := PhysicalEnvelope.literal_mem bg assigned rev.symm q (raw_robust raw) source native
  let roles := ((action (d+2) idx).trans rev.symm).trans assignment
  let F : Frame α d M := ⟨bg,roles.toEmbedding.trans embed,fun j => disjoint (roles j),q,shift,phase (d+2) idx,gap⟩
  exact ⟨F,roles,eq.symm,rfl,rfl,fun _ => rfl⟩

end Round4.RendererRanks
