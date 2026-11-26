import Round4.EngineGeometry
import Round4.TranslatedDiscrepancy
import Quantitative.RendererOffsets
import Quantitative.GuardPositions
import Quantitative.PhysicalEnvelope
import Quantitative.BackgroundPosition

namespace Round4.RendererRanks
open Finset Real Round4.Catalogue CoefficientTwoPrecision
open StationaryCircle StationaryUpdate GuardCoordinates RendererOffsets
open SuperpermutationUpperBound.Transport

variable {α : Type} {M k d r h : Nat}

/-- The literal block start counts each stationary cut strictly before x once. -/
theorem block_start (bg : Fin M → α) (res : Fin k → α) (cuts : Fin k → Fin M) (x : Fin M) :
    blockStart bg res cuts x = x.val + (univ.filter fun i => (cuts i).val < x.val).card := by
  let pre := (List.finRange M).take x.val
  have unique : (pre.flatMap (controlsAt cuts)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun j _ => (List.nodup_finRange k).filter _, ?_⟩
    have dist : pre.Nodup := (List.nodup_finRange M).sublist (List.take_sublist ..)
    apply dist.imp
    intro a b ne i ha hb
    exact ne (((mem_controlsAt cuts a i).mp ha).symm.trans ((mem_controlsAt cuts b i).mp hb))
  have members : (pre.flatMap (controlsAt cuts)).toFinset = univ.filter fun i => (cuts i).val < x.val := by
    ext i
    simp only [List.mem_toFinset,List.mem_flatMap,mem_controlsAt,mem_filter,mem_univ,true_and]
    simp only [exists_eq_right']
    exact (List.mem_take_iff_idxOf_lt (List.mem_finRange (cuts i))).trans (by simp)
  unfold blockStart
  rw [flatMap_block_length]
  change pre.length + _ = _
  rw [show pre.length=x.val by simp [pre]]
  exact congrArg (x.val + ·) ((List.toFinset_card_of_nodup unique).symm.trans (congrArg card members))

/-- Row data in increasing physical slot order. The mobile uses the none role. -/
structure Frame (α : Type) (d M : Nat) [NeZero M] where
  bg : Fin M ↪ α
  label : Option (Fin (d+2)) ↪ α
  separate : ∀ j x, label j ≠ bg x
  shape : Shape (d+1) M
  shift : ZMod M
  phase : Fin (d+2) → Bool
  gap : Nat

namespace Frame
variable [NeZero M] (F : Frame α d M)

def cuts := EnvelopeDegree.phaseCuts F.shape F.shift F.phase
def res (i : Fin (d+2)) := F.label (some i)
def stationary := render F.bg F.res F.cuts
def literal := F.stationary.rotateLeft F.gap ++ [F.label none]
def anchored := insertLetter F.stationary (F.label none) (F.gap % F.stationary.length)

theorem length_stationary : F.stationary.length=M+(d+2) :=
  render_length _ _ _ F.bg.injective (F.label.injective.comp (Option.some_injective _)) (fun i => F.separate (some i))

theorem stationary_nodup : F.stationary.Nodup :=
  render_nodup _ _ _ F.bg.injective (F.label.injective.comp (Option.some_injective _)) (fun i => F.separate (some i))

theorem mobile_absent : F.label none ∉ F.stationary := by
  intro mem
  rcases (mem_render _ _ _ _).mp mem with ⟨i,hi⟩ | ⟨j,hj⟩
  · exact F.separate none i hi.symm
  · exact Option.some_ne_none j (F.label.injective hj)

theorem anchored_length : F.anchored.length=M+(d+2)+1 := by
  simp [anchored,F.length_stationary]

theorem anchored_nodup : F.anchored.Nodup :=
  (insertLetter_perm _ _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨F.mobile_absent,F.stationary_nodup⟩)

theorem anchored_rotates : F.anchored.IsRotated F.literal := by
  unfold anchored literal insertLetter
  rw [LiteralState.rotateLeft_eq_rotate,List.rotate_eq_drop_append_take_mod]
  simpa only [List.append_assoc] using
    (List.isRotated_append (l := F.stationary.take (F.gap % F.stationary.length) ++ [F.label none])
      (l' := F.stationary.drop (F.gap % F.stationary.length)))

theorem insertion_offset [DecidableEq α] (z : α) (hz : z ∈ F.stationary) :
    ∃ b ≤ 1, F.anchored.idxOf z = F.stationary.idxOf z+b := by
  let g := F.gap % F.stationary.length
  have split := List.take_append_drop g F.stationary
  have other : F.label none ≠ z := by intro eq; exact F.mobile_absent (eq ▸ hz)
  change (∃ b ≤ 1, (F.stationary.take g ++ [F.label none] ++ F.stationary.drop g).idxOf z = _)
  by_cases before : z ∈ F.stationary.take g
  · refine ⟨0,by decide,?_⟩
    have old := congrArg (List.idxOf z) split
    rw [List.idxOf_append_of_mem before] at old
    rw [List.append_assoc,List.idxOf_append_of_mem before,Nat.add_zero,old]
  · refine ⟨1,by decide,?_⟩
    have old := congrArg (List.idxOf z) split
    rw [List.idxOf_append_of_notMem before] at old
    rw [List.append_assoc,List.idxOf_append_of_notMem before,List.singleton_append,List.idxOf_cons_ne _ other]
    omega

theorem cuts_value (i : Fin (d+2)) :
    ((F.cuts i).val:ZMod M)=(F.shape i).val+F.shift+(F.phase i).toNat := by
  have eq := EnvelopeDegree.phaseCuts_represents F.shape F.shift F.phase i
  cases p : F.phase i <;> simpa [cuts,BatchSafety.cutValue,RobustSafety.perturbed,RobustMatching.bit,p] using eq

theorem cuts_injective (raw : RawGeometry r h F.shape) : Function.Injective F.cuts := by
  intro i j eq
  apply RobustSafety.perturbed_injective _ (raw_robust raw) F.shift F.phase
  have e := congrArg BatchSafety.cutValue eq
  change BatchSafety.cutValue (EnvelopeDegree.phaseCuts _ _ _ i) = BatchSafety.cutValue (EnvelopeDegree.phaseCuts _ _ _ j) at e
  rw [EnvelopeDegree.phaseCuts_represents,EnvelopeDegree.phaseCuts_represents] at e
  exact e

theorem count_discrepancy (raw : RawGeometry r h F.shape) (bal : BalancedShape r F.shape) (x : Fin M) :
    |((univ.filter fun i => (F.cuts i).val < x.val).card:ℝ) - (d+2)*((x.val:ℝ)/M)| ≤ 26*√(r:ℝ)+1 := by
  have b := phased_discrepancy F.shape raw.sorted bal F.phase (-F.shift) x.val x.isLt.le
  have c (i) : (((F.shape i).val:ZMod M) - -F.shift + (F.phase i).toNat).val=(F.cuts i).val := by
    rw [sub_neg_eq_add,← F.cuts_value,ZMod.val_natCast_of_lt (F.cuts i).isLt]
  simp only [c,Finset.sum_boole] at b
  exact b

end Frame
end Round4.RendererRanks
