import Round4.FlagWitness
import Round4.PaidWindows

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.RendererRanks Round4.GuardPatterns Round4.GuardSampling Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ]
variable {M m d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable
variable {x : Fin (d+3) ≃ Option K} {a : Line K}

noncomputable def stationaryFlags (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : Nat)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (w : Guards x a ↪ Sites M)
    (cat : Neighbour x a → Finset (Shape (d+1) M)) : Finset (ZMod M × Flag) :=
  ((univ : Finset (ZMod M × Neighbour x a × Fin (d+2))).filter (fun p =>
    ∃ c, Nonempty (FlagWitness p.2.1 embed q r h w (cat p.2.1) p.1 p.2.2 c))).image
    (fun p => (p.1,(role p.2.1,slot p.2.2)))

theorem mem_stationaryFlags (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : Nat)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (w : Guards x a ↪ Sites M)
    (cat : Neighbour x a → Finset (Shape (d+1) M)) (e : ZMod M × Flag) :
    e∈stationaryFlags embed q r h role slot w cat ↔ ∃ b j c, e.2=(role b,slot j) ∧
      Nonempty (FlagWitness b embed q r h w (cat b) e.1 j c) := by
  constructor
  · intro mem; obtain ⟨⟨t,b,j⟩,ok,rfl⟩ := mem_image.mp mem
    obtain ⟨c,W⟩ := (mem_filter.mp ok).2
    exact ⟨b,j,c,rfl,W⟩
  · rintro ⟨b,j,c,eq,W⟩
    exact mem_image.mpr ⟨(e.1,b,j),mem_filter.mpr ⟨mem_univ _,c,W⟩,Prod.ext rfl eq.symm⟩

end Round4.AffineBlocks
