import Round4.ChangedBatches
import Quantitative.NormalSegments
import Quantitative.ClosedTrace
import Quantitative.TraceRowBounds

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision SuperpermutationUpperBound PositiveParking
open LiteralState StationaryCircle LiteralSchedule PositiveSchedule TargetTrace TraceComposition
open TraceSteps RobustMatching BatchSafety ActualCyclicMatching NormalSegments TraceRowBounds
open MacroCatalogue FiniteProgram

def cleanBatches : Bool → List Macro → Nat
  | _, [] => 0
  | parked, .normal :: p => (!parked).toNat + cleanBatches false p
  | _, .parking _ :: p => cleanBatches true p

theorem partition_batches (parked : Bool) (p : List Macro) :
    cleanBatches parked p + changedBatches parked p = batchCount p := by
  induction p generalizing parked with
  | nil => rfl
  | cons a p ih =>
    cases a <;> cases parked <;> simp [cleanBatches, changedBatches, batchCount] <;>
      have h := ih false <;> have h' := ih true <;> omega

/-- Count clean normals in the actual trace of an arbitrary repair program.
A leading cleanup (parked = true) needs no initial-head hypothesis. -/
theorem rows_of_clean_normals {M k : Nat} [NeZero M] {α : Type} [DecidableEq α]
    (hk : 0 < k) (hM : 2 ≤ M) (q : Fin k → Fin M) (hmono : StrictMono q)
    (hrobust : Robust (fun i => cutValue (q i))) (hzero : q ⟨0,hk⟩ = 0)
    (background : Fin M → α) (p : List Macro) (parked : Bool)
    (labels : Option Nat → α) (trans : Fin M) (gap : Nat) (sweeps : List Nat) (finalGap : Nat)
    (trace : Trace (by omega) background (FiniteProgram.word k p)
      labels (fun i => q i.rev + trans) gap sweeps finalGap)
    (nd : (renderedBase background labels (fun i => q i.rev + trans) gap).Nodup)
    (len : (renderedBase background labels (fun i => q i.rev + trans) gap).length = M+k+1)
    (head : parked = false →
      ((render background (residents labels) (fun i => q i.rev + trans)).rotateLeft gap).head? =
        some (residents (k := k) labels ⟨k-1,by omega⟩)) (sat : α) :
    cleanBatches parked p * ((k-1)*M + k*(k+1)+1) ≤
      (scheduleRows sat sweeps (renderedBase background labels (fun i => q i.rev + trans) gap)).length := by
  induction p generalizing parked labels trans gap sweeps with
  | nil => simp [cleanBatches]
  | cons a p ih =>
    let first := FiniteProgram.word k [a]
    have words : FiniteProgram.word k (a::p) = first ++ FiniteProgram.word k p :=
      FiniteProgram.word_append k [a] p
    rw [words] at trace
    obtain ⟨s1,s2,gap',hs,ht1,ht2⟩ := split_append (by omega) background first
      (FiniteProgram.word k p) labels (fun i => q i.rev + trans) gap sweeps finalGap trace
    let labels' := executeLabels first labels
    let trans' := translationCut (batchCount [a] : ZMod M) + trans
    have cuts : executeCuts (show 0 < M by omega) first (fun i => q i.rev + trans) =
        fun i => q i.rev + trans' := program_cuts _ [a] _ trans
    have ep := endpoint_properties hM background first labels _ gap s1 gap' ht1 nd len
    have addRows := rows_append_length (show 0 < M by omega) background first labels
      (fun i => q i.rev + trans) gap s1 s2 gap' ht1 sat
    rw [cuts] at ep ht2 addRows
    rw [hs, addRows]
    let next := decide (a ≠ .normal)
    have nextHead : next = false →
        ((render background (residents labels') (fun i => q i.rev + trans')).rotateLeft gap').head? =
        some (residents (k := k) labels' ⟨k-1,by omega⟩) := by
      intro h
      have ha : a = .normal := by simpa [next] using h
      have hlast : first.getLast? = some (⟨k-1,by omega⟩ : Fin k) := by
        subst a; exact word_last_normal k hk []
      have hh := ClosedTrace.trace_last_head (show 0 < M by omega) background first labels
        (fun i => q i.rev + trans) gap s1 gap' ht1 _ hlast
      rw [cuts] at hh; exact hh
    have tail := ih next labels' trans' gap' s2 ht2 ep.1 ep.2 nextHead
    cases a with
    | parking c =>
      exact tail.trans (Nat.le_add_left _ _)
    | normal =>
      cases parked with
      | true =>
        change (0 + cleanBatches false p) * _ ≤ _
        rw [Nat.zero_add]
        exact tail.trans (Nat.le_add_left _ _)
      | false =>
        have normTrace : Trace (by omega) background (repeatWord 1 (List.finRange k))
            labels (fun i => q i.rev + trans) gap s1 gap' := by
          rw [← word_replicate_normal]
          exact ht1
        have hn := (translated_counts hM hk q hmono hrobust hzero background 1 labels trans
          gap s1 gap' normTrace nd len (head rfl) sat).1
        rw [Nat.one_mul] at hn
        change (1 + cleanBatches false p) * _ ≤ _ + _
        rw [Nat.add_mul, Nat.one_mul, hn]
        exact Nat.add_le_add_left tail _

/-- Local row density at the surviving precision. A dirty fraction at
most 1/(50r) more than suffices for the paper's 1/25 loss. -/
theorem row_floor {M k changes rows : Nat} (hcount : 50*(k+1)*changes ≤ M)
    (hclean : (M - changes) * ((k-1)*M + k*(k+1)+1) ≤ rows) :
    25*(k-1)*M^2 ≤ 25*rows + M^2 := by
  have hc : changes ≤ M := by nlinarith
  have hl := Nat.le_trans (Nat.mul_le_mul_left (M-changes)
    (show (k-1)*M ≤ (k-1)*M + k*(k+1)+1 by omega)) hclean
  have hsum : M-changes+changes = M := by omega
  have hpaid := Nat.mul_le_mul_right M hcount
  have hsmall := Nat.mul_le_mul_right (changes*M) (show k-1 ≤ k+1 by omega)
  have heq := congrArg (fun x => x*((k-1)*M)) hsum
  change (M-changes+changes)*((k-1)*M) = M*((k-1)*M) at heq
  nlinarith only [hl,heq,hpaid,hsmall,Nat.zero_le ((k+1)*changes*M)]

private theorem leading_cleanup (p : List Macro) :
    changedBatches true p ≤ changedBatches false p + 1 := by
  cases p with
  | nil => decide
  | cons a p => cases a <;> simp [changedBatches, Nat.add_comm]

/-- Row density on the very same trace as the repair schedule, counting the
initial normal conservatively as a cleanup regardless of the starting head. -/
theorem trace_row_floor {M k : Nat} [NeZero M] {α : Type} [DecidableEq α]
    (hk : 0 < k) (hM : 2 ≤ M) (q : Fin k → Fin M) (hmono : StrictMono q)
    (hrobust : Robust (fun i => cutValue (q i))) (hzero : q ⟨0,hk⟩ = 0)
    (background : Fin M → α) (p : List Macro) (hbatch : batchCount p = M)
    (hprice : 50*(k+1)*(changedBatches false p+1) ≤ M)
    (labels : Option Nat → α) (gap : Nat) (sweeps : List Nat) (finalGap : Nat)
    (trace : Trace (by omega) background (FiniteProgram.word k p) labels (fun i => q i.rev) gap sweeps finalGap)
    (nd : (renderedBase background labels (fun i => q i.rev) gap).Nodup)
    (len : (renderedBase background labels (fun i => q i.rev) gap).length = M+k+1) (sat : α) :
    25*(k-1)*M^2 ≤ 25*(scheduleRows sat sweeps (renderedBase background labels (fun i => q i.rev) gap)).length + M^2 := by
  have head : true = false → ((render background (residents labels) (fun i => q i.rev + (0 : Fin M))).rotateLeft gap).head? =
      some (residents (k := k) labels ⟨k-1,by omega⟩) := by simp
  have h := rows_of_clean_normals hk hM q hmono hrobust hzero background p true labels 0 gap sweeps finalGap
    (by simpa using trace) (by simpa using nd) (by simpa using len) head sat
  simp only [add_zero] at h
  have total := partition_batches true p
  rw [hbatch] at total
  apply row_floor ((Nat.mul_le_mul_left _ (leading_cleanup p)).trans hprice)
  rwa [show M - changedBatches true p = cleanBatches true p by omega]

end Round4.PeriodicRepair
