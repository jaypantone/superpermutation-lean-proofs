import Quantitative.NormalSegments
import Quantitative.TranslatedRenderer
import Arrow.Sequence

/-! Generalization of the translated normal sweep count. It suffices
to charge steps whose target indices are increasing. -/
namespace Arrow
open CoefficientTwoPrecision
open SuperpermutationUpperBound
open PositiveParking LiteralState StationaryCircle LiteralSchedule PositiveSchedule
open TargetTrace TraceSteps TraceLocalSimplicity RobustMatching BatchSafety
open PhasedControlOrder NormalCuts NormalPrefixes NormalTraceHeads ActualCyclicMatching
open NormalActualSweeps NormalArithmetic NormalExactCount BatchPrefixes NormalSegments

variable {M k : Nat} {α : Type} [NeZero M]


def location (q : Fin k → Fin M) (i : Fin k) := (q i.rev).val+i.rev.val

theorem descent [DecidableEq α] (hM : 2 ≤ M) (hk : 0 < k)
    (q : Fin k → Fin M) (hmono : StrictMono q)
    (hrobust : Wide (fun i => cutValue (q i))) (hzero : q ⟨0, hk⟩ = 0)
    (background : Fin M → α) (batches : List (List (Fin k)))
    (orders : ∀ o∈batches, o.Perm (List.finRange k)) (labels : Option Nat → α)
    (gap : Nat) (sweeps : List Nat) (finalGap : Nat)
    (htrace : Trace (by omega) background batches.flatten labels (fun rank => q rank.rev) gap sweeps finalGap)
    (hnodup : (renderedBase background labels (fun rank => q rank.rev) gap).Nodup)
    (hlen : (renderedBase background labels (fun rank => q rank.rev) gap).length = M + k + 1)
    (n : Nat) (hnword : n < batches.flatten.length) (r s : Fin k)
    (hprev : (batches.flatten.take n).getLast?=some r)
    (htarget : batches.flatten[n]=s) (big : 4≤M) :
    location q s ≤ movesAt sweeps n + location q r ∧
    (r<s → M+k+location q s ≤ movesAt sweeps n + location q r) := by
  let word := batches.flatten
  let initial := renderedBase background labels (fun rank => q rank.rev) gap
  let currentLabels := executeLabels (word.take n) labels
  let currentCuts := executeCuts (show 0 < M by omega) (word.take n) (fun rank => q rank.rev)
  let physicalResident : Fin k → α := fun i => residents currentLabels i.rev
  let phase := fun i : Fin k => prefixPhases batches n i.rev
  let current := phased hM q hrobust ⟨0, hk⟩ hzero phase
  let translation := translationCut ((n / k : Nat) : ZMod M)
  have hphysical : (fun i => currentCuts i.rev) = fun i => current i + translation := by
    funext i; apply cutValue_injective
    dsimp only [currentCuts,word,current,translation]
    rw [executeCuts_value,cutValue_add,phased_value,translationCut_value,Fin.rev_rev,
      prefix_count_phase hk batches orders n hnword.le i.rev]
    unfold phase
    abel
  have hcurrentMono : StrictMono current :=
    phased_strictMono hM q hmono hrobust ⟨0, hk⟩ hzero _
  have hphysicalInj : Function.Injective (fun i : Fin k => currentCuts i.rev) := by
    rw [hphysical]
    intro i j hij
    exact hcurrentMono.injective (add_right_cancel hij)
  have hcutsInj : Function.Injective currentCuts := by
    intro i j hij
    have hrev : i.rev = j.rev := hphysicalInj (by simpa only [Fin.rev_rev] using hij)
    exact Fin.rev_injective hrev
  have hrender := RendererReindex.render_reindex background (residents currentLabels)
    currentCuts hcutsInj Fin.revPerm
  change render background physicalResident (fun i => currentCuts i.rev) =
    render background (residents currentLabels) currentCuts at hrender
  rw [hphysical] at hrender
  obtain ⟨middleGap, pre, hbase, hmoves, hsuffix⟩ :=
    trace_step (show 0 < M by omega) background word labels (fun rank => q rank.rev)
      gap sweeps finalGap n htrace hnword
  change baseAt sweeps initial n =
    (render background (residents currentLabels) currentCuts).rotateLeft middleGap ++
      [currentLabels none] at hbase
  change movesAt sweeps n < (render background (residents currentLabels) currentCuts).length at hmoves
  rw [← hrender] at hbase hmoves
  have hperm := baseAt_perm hM background word labels (fun rank => q rank.rev) gap sweeps finalGap n htrace
  have hndBase := hperm.nodup_iff.mpr hnodup
  have hbaseLength := hperm.length_eq.trans hlen
  change (baseAt sweeps initial n).Nodup at hndBase
  change (baseAt sweeps initial n).length = M + k + 1 at hbaseLength
  rw [hbase] at hndBase hbaseLength
  have hnd : (render background physicalResident (fun i => current i + translation)).Nodup := by
    have h := (List.nodup_append.mp hndBase).1
    rw [LiteralState.rotateLeft_eq_rotate] at h
    exact List.nodup_rotate.mp h
  have hlength : (render background physicalResident (fun i => current i + translation)).length = M + k := by
    simp only [List.length_append, List.length_singleton,
      LiteralState.rotateLeft_eq_rotate, List.length_rotate] at hbaseLength
    omega
  rw [hlength] at hmoves
  have hcurrentHead := prefix_base_head (NeZero.pos M) background word labels (fun rank => q rank.rev)
    gap sweeps finalGap n htrace r hprev
  change (baseAt sweeps initial n).dropLast.head? =
    some (residents currentLabels r) at hcurrentHead
  rw [hbase, List.dropLast_concat] at hcurrentHead
  change word[n]=s at htarget
  change fullIterate (movesAt sweeps n) (baseAt sweeps initial n) =
    pre ++ [residents currentLabels word[n], background (currentCuts word[n]), currentLabels none] at hsuffix
  rw [hbase, htarget] at hsuffix
  have htargetCut := congrFun hphysical s.rev
  simp only [Fin.rev_rev] at htargetCut
  rw [htargetCut] at hsuffix
  have hsuffixPhysical : fullIterate (movesAt sweeps n)
      ((render background physicalResident (fun i => current i + translation)).rotateLeft middleGap ++
        [currentLabels none]) =
      pre ++ [physicalResident s.rev,
        background (current s.rev + translation), currentLabels none] := by
    simpa only [physicalResident, Fin.rev_rev] using hsuffix
  have head : ((render background physicalResident (fun i => current i + translation)).rotateLeft middleGap).head? =
      some (physicalResident r.rev) := by simpa only [physicalResident,Fin.rev_rev] using hcurrentHead
  have start : (current r.rev).val+r.rev.val <
      (render background physicalResident (fun i => current i+translation)).length := by rw [hlength]; omega
  have finish : (current s.rev).val+s.rev.val+2 <
      (render background physicalResident (fun i => current i+translation)).length := by
    have bound : (q s.rev).val+2<M := by
      have gapS := last_gap hM q hrobust ⟨0,hk⟩ hzero s.rev
      by_contra! h
      have small : s.rev ≠ ⟨0,hk⟩ := by intro e; rw [e,hzero] at h; simp at h; omega
      apply no_unit_difference q hrobust s.rev ⟨0,hk⟩ small (-2) (by decide) (by decide)
      have hc := congrArg (fun i : Nat => (i:ZMod M)) (show (q s.rev).val+2=M by omega)
      rw [Nat.cast_add,ZMod.natCast_self] at hc
      simp only [cutValue,hzero,Fin.val_zero,Nat.cast_zero,sub_zero]
      push_cast at hc ⊢
      linear_combination hc
    rw [hlength]
    have := phaseNat_le (phase s.rev)
    dsimp only [current,phased]; omega
  have exactMoves := TranslatedRenderer.sweep_length background physicalResident current
    hcurrentMono translation hnd r.rev s.rev (currentLabels none) middleGap (movesAt sweeps n) pre
    start finish (by rw [hlength]; exact hmoves) head hsuffixPhysical
  rw [hlength] at exactMoves
  have A := phaseNat_le (phase r.rev)
  have B := phaseNat_le (phase s.rev)
  constructor
  · split_ifs at exactMoves <;> dsimp only [current,phased] at exactMoves <;> unfold location <;> omega
  intro rise
  have step : s.rev<r.rev := by simp only [Fin.lt_def,Fin.val_rev] at *; omega
  have far : (q s.rev).val+2 < (q r.rev).val := by
    have spaced := increasing_gap q hmono hrobust _ _ step
    by_contra! close
    apply no_unit_difference q hrobust r.rev s.rev (ne_of_gt step) 2 (by decide) (by decide)
    have val : (q r.rev).val=(q s.rev).val+2 := by omega
    unfold cutValue; rw [val,Nat.cast_add]; norm_num
  have lt : s.rev.val<r.rev.val := step
  have gt : ¬ ((current r.rev).val + r.rev.val ≤ (current s.rev).val + s.rev.val + 2) := by
    dsimp only [current,phased]; omega
  rw [ite_eq_right gt] at exactMoves
  dsimp only [current,phased] at exactMoves
  unfold location
  omega

end Arrow

