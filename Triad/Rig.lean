import Triad.TreeRows
import Triad.TopBoxes

/-! Make the online request rule explicit for each history, including
its own initial time and free phase values. The request definition at
an index uses the script only through the current bare job and earlier
levels. All these controllers act on the same physical boards. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Marker Ledger Triad

theorem Timeline.Script.trim {K : Arity} {H n m : ℕ} {f : ℕ → Job}
    (a : Script K H n f) (mn : m≤n) : Script K H m f where
  legal _ l := a.legal _ (by omega)
  next _ l := a.next _ (by omega)
  root := a.root
  child := a.child
  zero := a.zero
  normal _ l := a.normal _ (by omega)
  memory _ l := a.memory _ (by omega)

theorem Kit.request_eq {f g : ℕ → Job} {q : ℕ}
    (e : (f q).bare=(g q).bare)
    (past : ∀ j, j < q → (f j).d=(g j).d) (K : Arity) (time : ℕ) (B : Latent)
    (L : Lights) (new old amount receipt : Message) :
    ticketFor K f time B q L new old amount receipt =
      ticketFor K g time B q L new old amount receipt := by
  have delayedSame (r : ℕ) (h : 0<r) (m : Message) : delayed f q r m=delayed g q r m := by
    unfold delayed
    split
    · rw [past _ (by omega)]
    rfl
  have d : (f q).d=(g q).d := by have he := congrArg Job.d e; exact he
  have u : updates f q new old amount receipt=updates g q new old amount receipt := by
    unfold updates
    rw [d,delayedSame _ (by decide : 0<2),delayedSame _ (by decide : 0<3)]
  unfold ticketFor
  rw [u]
  have he := congrArg (fun p => wanted (time+q) p K B L (updates g q new old amount receipt)) e
  exact he

structure Rig (α U : Type*) (s t : ℕ) where
  tag : α → Triad.Tag s
  tray : Box → Panel U s t
  limit : ℕ → ℕ
  mono : Monotone limit
  band : ∀ z u a, (tray z).enabled u a →
    limit (z.height-1) ≤ a.level.val ∧ a.level.val < limit z.height
  assign : Box → Ticket → U
  valid : ∀ z w, (tray z).allowed (assign z w)

namespace Rig
variable {α U : Type*} {s t : ℕ} (R : Rig α U s t)
  (K : Arity) (f : ℕ → Job) (time : ℕ) (B : Latent)

abbrev State := {x : Stack α U s t // x.valid R.tag}
def rig : Kit α U Ticket s t where
  tag := R.tag
  tray := R.tray
  limit := R.limit
  mono := R.mono
  band := R.band
  choose p w h := R.assign (p.box h) w
  valid _ _ _ := R.valid _ _
  request := Kit.ticketFor K f time B

def static : Kit α U Ticket s t := R.rig (fun _ => 0)
  (fun _ => ⟨0,0,0,0,0,fun _ => 0⟩) 0 (fun _ => 0)

def active (H : ℕ) : Device R.State Ticket Lights := (R.rig K f time B).device K H

theorem sections : (R.rig K f time B).SectionRule := by
  intro p r u h e
  exact congrArg (fun z => R.assign z u) e

theorem calibrated (q : ℕ) :
    (R.rig K f time B).Calibrated R.assign K f time B q :=
  fun _ _ _ _ _ _ _ => rfl

variable {R K f time B} {H n m q r : ℕ} {g : ℕ → Job}
  {v : ℕ → Virtual R.State Entry} {b : ℕ → Ticket}

theorem compile (same : ∀ j, j≤q → (f j).bare=(g j).bare) :
    (R.rig K f time B).Calibrated R.assign K g time B q := by
  intro h lo L new old amount receipt
  apply congrArg (R.assign ((g q).box h))
  exact Kit.request_eq (same _ le_rfl) (fun j l => by have h := congrArg Job.d (same j l.le); exact h) _ _ _ _ _ _ _ _

theorem restrict (T : (R.active K g time B H).Trace H g time v K m b)
    (a : Script K H m g) (qm : q<m)
    (same : ∀ j, j≤q → (f j).bare=(g j).bare) :
    (R.active K f time B H).Trace H g time v K (q+1) b where
  law := (R.rig K f time B).laws _ _
  walk := (a.trim qm).toWalk
  root := a.root
  step j l := T.step j (by omega)
  choice j l := by
    right
    rw [T.online_command (show j<m by omega)]
    exact (Kit.request_eq (same _ (by omega)) (fun k h => by have u := congrArg Job.d (same k (by omega)); exact u)
      K time B _ _ _ _ _).symm
  cap := by
    rintro z ⟨i,l,rfl⟩
    exact T.cap _ ⟨i,by omega,rfl⟩

end Rig
end
end Barrier

