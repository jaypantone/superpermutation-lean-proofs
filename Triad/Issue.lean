import Triad.LeafCover

/-! An online job is issued before installing its barrier. The record
and ticket in this module read only the current and earlier data.
In particular, they do not use v (q+1) or the barrier of f q. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Ledger Marker
open scoped Classical
variable {α U : Type*} {s t : ℕ} (R : Rig α U s t)
  (K : Arity) (H time : ℕ) (B : Latent) (f : Log) (v : ℕ → Virtual R.State Entry)
  (p : Job) (q : ℕ)

def forecastAt (x : R.State) := (R.static.device K H).message H p x
def slotAt : Entry := ((time+q)%64,p.d)

def update (x : Virtual R.State Entry) : File :=
  let u := slotAt time p q
  Function.update x.R u (x.R u + R.forecastAt K H p x.raw)

def issue : Ticket :=
  Kit.ticketFor K f time B q (R.static.info (f q) (v q).raw)
    (R.update K H time (f q) q (v q) (slotAt time (f q) q))
    (if 2≤q then Device.written f time v (q-2) else 0)
    (if 2≤q then R.forecastAt K H (f (q-2)) (v (q-2)).raw else 0)
    (if 3≤q then Device.written f time v (q-3) else 0)

def move (w : Ticket) (x y : R.State) :=
  ∃ h, p.g≤h ∧ h≤H ∧ R.static.edge p w h x y ∧
    ∀ r, p.g≤r → r<h → ¬∃ z, R.static.edge p w r x z

structure Accepted (y : Virtual R.State Entry) : Prop where
  set : y.R=R.update K H time (f q) q (v q)
  turn : R.move H (f q) (R.issue K H time B f v q) (v q).raw y.raw
  stop : Settled (R.static.grade y.raw) (f q)

def Ordered (n : ℕ) := ∀ i, i<n → R.Accepted K H time B f v i (v (i+1))

variable {R K H time B f v p q}
  {n : ℕ} {g : Log} {z : ℕ → Virtual R.State Entry} {r : Job}

theorem eq_update (R : Rig α U s t) (K : Arity) (H time : ℕ) (B : Latent)
    (f : Log) (q : ℕ) (x : Virtual R.State Entry) :
    ((R.active K f time B H).program H f time).record q x=R.update K H time (f q) q x := by
  unfold Program.record
  rw [Subsingleton.elim (fun a b : Entry => Classical.propDecidable (a=b)) (inferInstance : DecidableEq Entry)]
  rfl

theorem eq_issue (R : Rig α U s t) (B : Latent) {v : ℕ → Virtual R.State Entry}
    (set : (v (q+1)).R=R.update K H time (f q) q (v q)) :
    (R.active K f time B H).actual H f time v q=R.issue K H time B f v q := by
  unfold Device.actual issue
  unfold Device.written
  rw [set]
  rfl

theorem eq_move (R : Rig α U s t) (K : Arity) (H time : ℕ) (B : Latent)
    (f : Log) (q : ℕ) (w : Ticket) (x y : R.State) :
    ((R.active K f time B H).layout H f).Fire q w x y ↔ R.move H (f q) w x y := by
  constructor
  · rintro ⟨h,a,b,c,d⟩
    exact ⟨h,a,b,c,d⟩
  rintro ⟨h,a,b,c,d⟩
  exact ⟨h,a,b,c,d⟩

theorem bare_update (R : Rig α U s t) (K : Arity) (H time q : ℕ)
    (e : p.bare=r.bare) (x : Virtual R.State Entry) :
    R.update K H time p q x=R.update K H time r q x := by
  have he := congrArg (fun p => R.update K H time p q x) e
  exact he

theorem bare_move (R : Rig α U s t) (H : ℕ) (e : p.bare=r.bare) (w : Ticket)
    (x y : R.State) : R.move H p w x y ↔ R.move H r w x y := by
  have he := congrArg (fun p => R.move H p w x y) e
  exact iff_of_eq he

theorem issue_eq (R : Rig α U s t) (K : Arity) (H time : ℕ) (B : Latent)
    {v z : ℕ → Virtual R.State Entry} (past : Same f g q) (e : (f q).bare=(g q).bare)
    (old : ∀ i, i≤q → v i=z i) :
    R.issue K H time B f v q=R.issue K H time B g z q := by
  have w (i : ℕ) (lt : i<q) : Device.written f time v i=Device.written g time z i := by
    unfold Device.written Device.key Window.indexAt
    rw [old _ lt,past _ lt]
  have b : slotAt time (f q) q=slotAt time (g q) q := by
    have h := congrArg (fun p => slotAt time p q) e
    exact h
  have eq : R.static.info (f q) = R.static.info (g q) := by
    have h := congrArg (fun p => R.static.info p) e
    exact h
  unfold issue
  rw [Kit.request_eq e (fun j l => congrArg Job.d (past _ l)),old _ le_rfl,eq,
    R.bare_update K H time q e,b]
  by_cases l : 2≤q
  · rw [ite_eq_left l,ite_eq_left l,ite_eq_left l,ite_eq_left l,w _ (by omega),
      past (q-2) (by omega),old (q-2) (by omega)]
    by_cases m : 3≤q
    · rw [ite_eq_left m,ite_eq_left m,w _ (by omega)]
    simp only [ite_eq_right m]
  have h : ¬3≤q := by omega
  simp only [ite_eq_right l,ite_eq_right h]

theorem Ordered.change (a : R.Ordered K H time B f v n) (logs : Same f g n)
    (states : ∀ i, i≤n → v i=z i) : R.Ordered K H time B g z n := by
  intro i lt
  obtain ⟨set,turn,stop⟩ := a i lt
  have e := logs i lt
  have u := R.issue_eq K H time B (show Same f g i from fun _ b => logs _ (by omega))
    (congrArg Job.bare e) (show ∀ j, j≤ i → v j=z j from fun _ b => states _ (by omega))
  rw [e,states _ lt,states i lt.le] at set
  rw [e,u,states i lt.le,states _ lt] at turn
  rw [e,states _ lt] at stop
  exact ⟨set,turn,stop⟩

end
end Barrier.Rig

