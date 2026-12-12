import Round4.SectionOne
import Round4.MeetingWindows

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n R m M r d h J : Nat}

theorem total_guards (x : Fin (d+3) ≃ Option K) (a : Line K) :
    Fintype.card (Guards x a)=(d+3)*Fintype.card K-(d+3) := by
  rw [Fintype.card_coe,Finset.card_compl,block_card,Fintype.card_prod,Fintype.card_fin]

end Round4.AffineBlocks
