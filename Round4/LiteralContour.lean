import Arrow.Cost
import Arrow.Same

variable [Wave.Plan]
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
    (hk : Arrow.Sized k) (p : Arrow.Clock (k+1) M) : Prop :=
  ∃ C : SourceContour (controls ++ old) (M+k-1), ∃ gap sweeps finalGap,
    Trace (show 0 < M from NeZero.pos M) (shiftedBackground background origin) (p.word hk)
      (engineLabels embed assignment) (fun rank => q rank.rev) gap sweeps finalGap ∧
    C.rows = scheduleRows 9 sweeps (renderedBase (shiftedBackground background origin)
      (engineLabels embed assignment) (fun rank => q rank.rev) gap) ∧
    scheduleEnd sweeps (renderedBase (shiftedBackground background origin) (engineLabels embed assignment)
      (fun rank => q rank.rev) gap) = renderedBase (shiftedBackground background origin)
      (engineLabels embed assignment) (fun rank => q rank.rev) gap ∧
    C.rows.Pairwise (fun first last => ¬first.base.IsRotated last.base) ∧
    (∀ row ∈ C.rows, InsertionAbove controls old row.base) ∧
    (C.rows.map Row.charge).sum = 2*M*k ∧ portGcd C.rows (M+k-1) ≤ k ∧
    25*(k-1)*M^2 ≤ 25*C.rows.length + M^2


theorem literal {M k : Nat} [NeZero M] {Control : Type}
    (hk : Arrow.Sized k) (hm : 2*k ≤ M)
    (controls old : List Nat) (hold : 0 < old.length)
    (hA : (controls ++ old).Nodup) (hsatellite : 9 ∉ controls ++ old)
    (background : Fin M → Nat) (embed : Control → Nat)
    (hbackground : Function.Injective background) (hembed : Function.Injective embed)
    (hdisjoint : ∀ c i, embed c ≠ background i)
    (hsupport : ∀ x, x ∈ controls ++ old ↔ (∃ i, background i = x) ∨ ∃ c, embed c = x)
    (hcontrols : ∀ c, embed c ∈ controls)
    (hprojection : CyclicEq old (((List.finRange M).map background).filter (fun a => decide (a ∉ controls))))
    (q : Fin k → Fin M) (hmono : StrictMono q) (hrobust : Wide (fun i => cutValue (q i)))
    (hzero : q ⟨0, by have := hk.big; omega⟩ = 0) (A : Role k ≃ Control)
    (a : Arrow.Pace (k+1) M) (p : Arrow.Clock (k+1) M) (u : ℕ) (ok : Arrow.Follows a u p) :
    Realized controls old background embed (Arrow.state A (p.phase 0)) q 0 hk p := by
  have large := hk.big
  let assignment := Arrow.state A (p.phase 0)
  obtain ⟨C,gap,sweeps,fg,tr,rows,closed,simple,insert,charge,ports⟩ :=
    Arrow.Source.construct_program (by omega) hm controls old hold hA hsatellite
      background embed hbackground hembed hdisjoint hsupport hcontrols hprojection
      assignment q hmono hrobust hzero 0 hk p (p.complete hk A)
  refine ⟨C,gap,sweeps,fg,tr,rows,closed,simple,insert,charge,ports,?_⟩
  let bg := shiftedBackground background 0
  have inj := shifted_injective background hbackground 0
  have dis : ∀ c i, embed c ≠ bg i := fun c i => hdisjoint c (i+0)
  rw [rows]
  exact Arrow.cost (by omega) hk q hmono hrobust hzero bg p
    (engineLabels embed assignment) gap sweeps fg tr
    (SourceAlphabet.base_nodup bg embed inj hembed dis assignment _ gap)
    (SourceAlphabet.base_length bg embed inj hembed dis assignment _ gap) 9 u a ok

end Round4.PeriodicRepair
