import Triad.Overlay
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod

/-! A physical word. The header, parked phases, lights, clock
and file use separate coordinates. The last coordinate overlays
temporary data and the lower address. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

abbrev Header := Marker.Label → Digit
abbrev Display := (Header × Latent) × (Lights × Trit) × (Fields × File) × Fields

def shown (X : Badge) := showAt X.face (signCode X.face.phase (X.B X.face.phase) X.sign)
def records (X : Badge) := X.log.page.logs X.time
def stubs (X : Badge) := X.log.page.receipts X.time
def temporary (X : Badge) := weave (shown X) (records X) (stubs X)
def address (X : Badge) : Fields := fun i => trits (placeAt X.place i)

def printAt (c : Config) (d : Width) (X : Badge) : Display :=
  ((unit X.face.label,park X.face X.B),(X.light,X.path c.H),
    (counter c X.clock,X.log.R),combine d (address X) (temporary X))

variable {d : Width}

def Difference (c : Config) (d : Width) (X Y V W : Badge) :=
  printAt c d Y-printAt c d X=printAt c d W-printAt c d V

structure Main (c : Config) (X Y V W : Badge) : Prop where
  label : unit Y.face.label-unit X.face.label=unit W.face.label-unit V.face.label
  latent : park Y.face Y.B-park X.face X.B=park W.face W.B-park V.face V.B
  lamps : Y.light-X.light=W.light-V.light
  path : Y.path c.H-X.path c.H=W.path c.H-V.path c.H
  clock : counter c Y.clock-counter c X.clock=counter c W.clock-counter c V.clock
  file : Y.log.R-X.log.R=W.log.R-V.log.R

structure SameStep (c : Config) (X Y V W : Badge) : Prop extends Main c X Y V W where
  index : address Y-address X=address W-address V
  mark : shown Y-shown X=shown W-shown V
  logs : records Y-records X=records W-records V
  receipts : stubs Y-stubs X=stubs W-stubs V

theorem Difference.iff :
    Difference c d X Y V W ↔ Main c X Y V W ∧
    combine d (address Y-address X) (temporary Y-temporary X)=
      combine d (address W-address V) (temporary W-temporary V) := by
  unfold Difference printAt
  simp only [Prod.mk_sub_mk,Prod.mk.injEq,combine_sub]
  constructor
  · rintro ⟨⟨l,p⟩,⟨r,a⟩,⟨s,t⟩,q⟩
    exact ⟨⟨l,p,r,a,s,t⟩,q⟩
  rintro ⟨⟨l,p,r,a,s,t⟩,q⟩
  exact ⟨⟨l,p⟩,⟨r,a⟩,⟨s,t⟩,q⟩

theorem Difference.main (e : Difference c d X Y V W) : Main c X Y V W :=
  (Difference.iff.mp e).1

theorem SameStep.difference (e : SameStep c X Y V W) : Difference c d X Y V W := by
  refine Difference.iff.mpr ⟨e.toMain,?_⟩
  rw [e.index,temporary,temporary,temporary,temporary,weave_sub,weave_sub,e.mark,e.logs,e.receipts]

def spare : Display := ((unit (0,0),0),(0,0),(0,0),0)

theorem impossible (c : Config) (d : Width) (X Y : Badge) : printAt c d Y-printAt c d X≠spare := by
  intro h
  have l : unit Y.face.label-unit X.face.label=unit (0,0) :=
    congrArg (fun a : Display => a.1.1) h
  by_cases t : X.face.label=Y.face.label
  · rw [t,sub_self] at l
    have e := congrFun l (0,0)
    simp [unit] at e
  have e := (orientation t X.face.label).2.mpr rfl
  change (unit Y.face.label-unit X.face.label) X.face.label = -1 at e
  rw [l,unit] at e
  split at e <;> revert e <;> decide

end
end Barrier.Lift.Wiring

