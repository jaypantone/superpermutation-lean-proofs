import Radius.Forecast
import Crest.Line
import Round4.SectionOne
import Round4.CatalogueAverage

variable [Wave.Plan]

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ]
variable {M m n R d r h J : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

def Survives (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : Nat)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat)
    (w : Guards x a ↪ Sites M) (cat : Neighbour x a → Finset (Shape (d+1) M)) : Prop :=
  let flags := stationaryFlags embed q r h role slot w cat
  ¬Crest.Conflict embed q r h w cat ∧ Radius.Light flags r

end Round4.AffineBlocks
