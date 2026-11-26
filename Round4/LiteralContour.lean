import Round4.CircularSchedule
import Round4.ContourRows
import Quantitative.LocalSourceContour

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision
open PositiveParking LiteralState StationaryCircle StationaryUpdate LiteralSchedule PositiveSchedule
open TargetTrace ClosedTrace MacroCatalogue FiniteRoles BatchSafety RobustMatching
open RepairIntervals SourceAlphabet OriginTransport SourceFamilyAdapter SourceAdvancement SourceUniverse
open SuperpermutationUpperBound

/-- All assertions concern the very same row list and trace. -/
def Realized {M k : Nat} [NeZero M] {Control : Type}
    (controls old : List Nat) (background : Fin M → Nat) (embed : Control → Nat)
    (assignment : Role k ≃ Control) (q : Fin k → Fin M) (origin : Fin M)
    (p : List Macro) : Prop :=
  ∃ C : SourceContour (controls ++ old) (M+k-1), ∃ gap sweeps finalGap,
    Trace (show 0 < M from NeZero.pos M) (shiftedBackground background origin) (FiniteProgram.word k p)
      (engineLabels embed assignment) (fun rank => q rank.rev) gap sweeps finalGap ∧
    C.rows = scheduleRows 9 sweeps (renderedBase (shiftedBackground background origin)
      (engineLabels embed assignment) (fun rank => q rank.rev) gap) ∧
    scheduleEnd sweeps (renderedBase (shiftedBackground background origin) (engineLabels embed assignment)
      (fun rank => q rank.rev) gap) = renderedBase (shiftedBackground background origin)
      (engineLabels embed assignment) (fun rank => q rank.rev) gap ∧
    C.rows.Pairwise (fun first last => ¬first.base.IsRotated last.base) ∧
    (∀ row ∈ C.rows, LiteralEnvelope.Envelope background (engineLabels embed assignment)
      (fun rank => q rank.rev) row.base) ∧
    (∀ row ∈ C.rows, InsertionAbove controls old row.base) ∧
    (C.rows.map Row.charge).sum = 2*M*k ∧ portGcd C.rows (M+k-1) ≤ k ∧
    25*(k-1)*M^2 ≤ 25*C.rows.length + M^2

/-- The program is chosen before spelling any of the role assignments.
Flags are expressed in phase-zero role coordinates. The avoidance conclusion
tracks each such role for every retained initial offset H*u. -/
theorem literal_repair {M k H : Nat} [NeZero M] {Control : Type}
    (hk : 4 ≤ k) (period : H ∣ k+1) (aligned : k+1 ∣ M) (space : 1 + 2*(k+1) ≤ M)
    (large : 100*(k+1)*(2*(k+1)+2) ≤ M)
    (flags : Finset (ZMod M × Flag))
    (budget : 100*(k+1)*(forbiddenCuts flags (H+2)).card ≤ M)
    (roles : ∀ e ∈ flags, roleIndex e.2.1 ≤ k)
    (cap : ∀ (cut : ZMod M) (b : Band),
      b.first ∈ (linearFlags flags cut).image Prod.fst →
      b.last ∈ (linearFlags flags cut).image Prod.fst →
      b.pad (H+2) ⊆ linearPads flags (H+2) cut →
      2*(labelsIn (linearFlags flags cut) b).card < H)
    (controls old : List Nat) (hold : 0 < old.length)
    (hA : (controls ++ old).Nodup) (hsatellite : 9 ∉ controls ++ old)
    (background : Fin M → Nat) (embed : Control → Nat)
    (hbackground : Function.Injective background) (hembed : Function.Injective embed)
    (hdisjoint : ∀ c i, embed c ≠ background i)
    (hsupport : ∀ x, x ∈ controls ++ old ↔ (∃ i, background i = x) ∨ ∃ c, embed c = x)
    (hcontrols : ∀ c, embed c ∈ controls)
    (hprojection : CyclicEq old (((List.finRange M).map background).filter (fun a => decide (a ∉ controls))))
    (q : Fin k → Fin M) (hmono : StrictMono q) (hrobust : Robust (fun i => cutValue (q i)))
    (hzero : q ⟨0, by omega⟩ = 0) :
    ∃ (cut : ZMod M) (p : List Macro),
      batchCount p = M ∧ k+1 ∣ normalCount p ∧ Macro.parking true ∉ p ∧
      changedBatches false p ≤ (forbiddenCuts flags (H+2)).card + 2*(k+1)+1 ∧
      (∀ e ∈ flags, ∀ u within : Nat, within ≤ k →
        execute PositiveParking.star ((programWord k p).take ((e.1-cut).val*k + within))
          (execute PositiveParking.star (repeatWord (H*u) (List.range k)) e.2.1) ≠ some e.2.2) ∧
      ∀ assignment : Role k ≃ Control,
        Realized controls old background embed assignment q ⟨cut.val,cut.val_lt⟩ p := by
  obtain ⟨cut,p,hb,hn,⟨ft,hf⟩,⟨lp,hl⟩,order,price,safe⟩ :=
    circular_repair period aligned space flags budget roles cap
  refine ⟨cut,p,hb,hn,order,price,safe,fun assignment => ?_⟩
  obtain ⟨C,gap,sweeps,fg,tr,rows,closed,simple,envelope,insert,charge,ports⟩ :=
    LocalSourceContour.construct_program hk (by omega) controls old hold hA hsatellite
      background embed hbackground hembed hdisjoint hsupport hcontrols hprojection
      assignment q hmono hrobust hzero ⟨cut.val,cut.val_lt⟩ p hb hn ft lp hf hl

  refine ⟨C,gap,sweeps,fg,tr,rows,closed,simple,envelope,insert,charge,ports,?_⟩
  let origin : Fin M := ⟨cut.val,cut.val_lt⟩
  let bg := shiftedBackground background origin
  have inj := shifted_injective background hbackground origin
  have dis : ∀ c i, embed c ≠ bg i := fun c i => hdisjoint c (i+origin)
  have price' := Nat.mul_le_mul_left (50*(k+1)) (Nat.succ_le_succ price)
  have affordable : 50*(k+1)*(changedBatches false p+1) ≤ M := by
    nlinarith only [price',budget,large]
  rw [rows]
  exact trace_row_floor (by omega) (by omega) q hmono hrobust hzero bg p hb affordable
    (engineLabels embed assignment) gap sweeps fg tr
    (SourceAlphabet.base_nodup bg embed inj hembed dis assignment _ gap)
    (SourceAlphabet.base_length bg embed inj hembed dis assignment _ gap) 9

end Round4.PeriodicRepair
