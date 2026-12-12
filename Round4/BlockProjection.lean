import Round4.StageAlphabet
import Round4.ShapeSeparation

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.RendererRanks CoefficientTwoPrecision FiniteRoles
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K} {controls old : List Nat}

/-- On a fixed grid line the row itself determines the entire guard placement.
The same projection test distinguishes different selected shapes even when the
role assignments and the parking programs are different. -/
theorem block_projection (A : StageAlphabet x controls old M) (a : Line K)
    (w v : Guards x a ↪ Sites M) (F G : Frame Nat d M)
    (raw : RawGeometry r h F.shape) (raw' : RawGeometry r h G.shape)
    (bgF : F.bg=A.bg a w) (bgG : G.bg=A.bg a v) (R S : Role (d+2) ≃ Fin (d+3))
    (namesF : ∀ l, F.label l=A.embed (point x a (R l)))
    (namesG : ∀ l, G.label l=A.embed (point x a (S l)))
    (sweepF : SweepMask F.phase) (sweepG : SweepMask G.phase)
    (compat : F.shape≠G.shape → ∀ dir dir' n n' z z',
      ((sweepSites F.shape dir n z)∩(sweepSites G.shape dir' n' z')).card<d+1)
    (hit : F.literal.IsRotated G.literal) : w=v ∧ F.shape=G.shape := by
  classical
  let keep (z : Nat) := decide (∀ c, A.embed (point x a c)≠z)
  have oldF i : keep (F.bg i)=true := by rw [bgF]; exact decide_eq_true (fun c => A.apart a w c i)
  have oldG i : keep (G.bg i)=true := by rw [bgG]; exact decide_eq_true (fun c => A.apart a v c i)
  have actF i : keep (F.label i)=false := by rw [namesF]; exact decide_eq_false (fun all => all _ rfl)
  have actG i : keep (G.label i)=false := by rw [namesG]; exact decide_eq_false (fun all => all _ rfl)
  have rot := (F.background_projection keep oldF actF).symm.trans ((CutExtraction.filter_isRotated _ _ keep hit).trans (G.background_projection keep oldG actG))
  rw [bgF,bgG] at rot
  refine ⟨placement_of_rotation _ _ (fun p => A.embed p.val) ((A.anchor ..).trans (A.anchor ..).symm) (A.guards a w) (A.guards a v) rot,?_⟩
  apply shape_of_same_block F G raw raw' keep oldF oldG actF actG (R.trans S.symm) _ sweepF sweepG hit compat
  intro i; rw [namesF,namesG]; simp

end Round4.AffineBlocks
