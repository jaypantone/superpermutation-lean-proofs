import Round4.TraceFrames
import Round4.ShapeSeparation

namespace Round4.RendererRanks
open Round4.Catalogue Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles MacroCatalogue BatchSafety RobustMatching RobustSafety PhysicalJointStates BatchPrefixes
variable {α C : Type} [DecidableEq α] {M d r h : Nat} [NeZero M]

private theorem literal_named (F : Frame α d M) (embed : C ↪ α) (A : Role (d+2) ≃ C)
    (names : ∀ i, F.label i=embed (A i)) :
    F.literal=ActualMatching.base F.bg embed A F.cuts F.gap := by
  change (StationaryCircle.render F.bg F.res F.cuts).rotateLeft _++_ = _
  rw [show F.res=ActualMatching.resident embed A by funext i; exact names (some i),names none]; rfl

private theorem frame_rep (F : Frame α d M) :
    Represents (fun i => cutValue (F.shape i)) F.shift F.phase F.cuts := by
  intro i; change ((F.cuts i).val:ZMod M)=((F.shape i).val:ZMod M)+F.shift+bit (F.phase i)
  rw [F.cuts_value]; cases F.phase i <;> simp [bit]

/-- Equality of two rows on the same anchored background and raw shape
matches each common resident at its own slot and at the same height.
This statement applies across different parking schedules as well. -/
theorem matched_height (F G : Frame α d M) (raw : RawGeometry r h F.shape) (large : 3≤d+2)
    (bg : G.bg=F.bg) (shape : G.shape=F.shape) (embed : C ↪ α) (A B : Role (d+2) ≃ C)
    (names : ∀ i, F.label i=embed (A i)) (names' : ∀ i, G.label i=embed (B i))
    (eq : F.literal.IsRotated G.literal) :
    ∀ i j, A (some i)=B (some j) → i=j ∧ F.shift+(F.phase i).toNat=G.shift+(G.phase j).toNat := by
  classical
  let keep (a : α) := decide (∃ i, F.bg i=a)
  have yes i : keep (F.bg i)=true := by simp [keep]
  have no c : keep (embed c)=false := by
    simp only [keep,decide_eq_false_iff_not]; rintro ⟨i,hit⟩
    exact F.separate (A.symm c) i ((names _).trans ((congrArg embed (A.apply_symm_apply _)).trans hit.symm))
  rw [literal_named F embed A names,literal_named G embed B names',bg] at eq
  have repG := frame_rep G; rw [shape] at repG
  have diag := ActualMatching.all_matches_diagonal large keep F.bg embed F.bg.injective embed.injective yes no
    _ (raw_robust raw) A B F.cuts G.cuts F.gap G.gap F.shift G.shift F.phase G.phase (frame_rep F) repG eq
  intro i j match_; obtain rfl := diag i j match_
  have same := ActualMatching.matched_cuts_eq keep F.bg embed F.bg.injective embed.injective yes no A B
    F.cuts G.cuts F.gap G.gap eq i i match_
  have z := congrArg (fun s : Fin M => (s.val:ZMod M)) same
  rw [F.cuts_value,G.cuts_value,shape] at z
  exact ⟨rfl,by linear_combination z⟩


end Round4.RendererRanks

