import Round4.StageSurvival
import Quantitative.FiniteRoles

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open MacroCatalogue FiniteRoles SuperpermutationUpperBound
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K} {a : Line K}

noncomputable def sharedRole (A : Role (d+2) ≃ Fin (d+3)) (b : Neighbour x a) : Option Nat :=
  (A.symm (sharedIndex b)).map Fin.val

end Round4.AffineBlocks
