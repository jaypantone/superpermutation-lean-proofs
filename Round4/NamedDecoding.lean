import Round4.PhysicalDecoding
import Round4.LocalHits

namespace Round4.GuardPatterns
open Finset Round4.Catalogue Round4.RendererRanks
variable {α : Type} [DecidableEq α] {M d r h h' : Nat} [NeZero M]

/-- Canonical private names determine the actual foreign stationary
permutation. Removing the two mobile roles assigns the private mobile
index to the shared letter in the exact-time list. -/
theorem named_decoding (F G : Frame α d M) (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (meet : F.literal.IsRotated G.literal) (sweep : SweepMask G.phase)
    (v j u : Fin (d+2)) (common : F.res j=G.res v) (y : Fin (d+2) → Fin M)
    (e : Equiv.Perm (Option (Fin (d+2)))) (shared : e (some v)=none) (mob : e none=some u)
    (positions : ∀ l z, e l=some z → F.bg (y z)=G.label l) :
    SingleTime F.shape F.shift j u y G.shape := by
  obtain ⟨keep,old,active,cut,res⟩ := private_erasure F G v j common y e shared positions
  apply physical_decoding F G rf rg keep old active meet sweep y j u (Equiv.removeNone e).symm _ cut res
  intro z; obtain ⟨l,rfl⟩ := (Equiv.removeNone e).surjective z
  rw [Equiv.symm_apply_apply]
  by_cases hl : l=v
  · subst l
    have hit : Equiv.removeNone e v=u := Option.some.inj ((Equiv.removeNone_none e shared).trans mob)
    simpa [hit] using common
  · cases role : e (some l) with
    | none => exact False.elim (hl (Option.some.inj (e.injective (role.trans shared.symm))))
    | some i =>
      have eq : Equiv.removeNone e l=i := Option.some.inj ((Equiv.removeNone_some e ⟨i,role⟩).trans role)
      have ne : i≠u := fun same => Option.some_ne_none l (e.injective (role.trans (same ▸ mob.symm)))
      simpa [eq,ne,Frame.res] using positions (some l) i role

end Round4.GuardPatterns

