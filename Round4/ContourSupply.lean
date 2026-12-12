import Round4.SurvivorContours
import Round4.CircleParity

variable [Wave.Plan]

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles SourceUniverse
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ] [Nonempty Θ]
variable {M m n R d r h J G : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K}
attribute [local instance 10] Classical.propDecidable

/-- One selected shape, guard injection, and anchored circle of the
chosen sign, all on one actual line of one common catalogue realization. -/
abbrev SurvivorIndex (embed : Point (d+3) K ↪ α) (r h : Nat) (E : Finset (Equiv.Perm (Fin (d+2))))
    (cats : Line K → Finset (Shape (d+1) M)) :=
  Σ i : Line K × ↥E, Σ q : ↥(cats i.1), ↥((univ : Finset (Guards x i.1 ↪ Sites M)).filter
    (fun w => Survives embed q.val r h (sharedRole (axis i.2.val)) (fun j => j.rev.val) w (fun b => cats b.val)))

end Round4.AffineBlocks
