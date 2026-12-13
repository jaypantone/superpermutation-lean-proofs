import Triad.Ticket

/-! Producing a section name from the online inputs in the paper.
The level of each previous record is read from the schedule. New and
erased values are built from the three delayed file reads. -/
namespace Barrier.Kit
noncomputable section
open Timeline Timeline.Job Ledger Marker

def delayed (f : ℕ → Job) (q lag : ℕ) (m : Message) : Record :=
  if lag ≤ q then some ⟨(f (q-lag)).d,m⟩ else none

def updates (f : ℕ → Job) (q : ℕ) (new old amount receipt : Message) : Demand :=
  ⟨⟨some ⟨(f q).d,new⟩,delayed f q 2 old,delayed f q 3 receipt⟩,amount⟩

def ticketFor (K : Arity) (f : ℕ → Job) (time : ℕ) (hidden : Latent)
    (q : ℕ) (L : Lights) (new old amount receipt : Message) : Ticket :=
  wanted (time+q) (f q) K hidden L (updates f q new old amount receipt)

variable {α U D : Type*} {s t : ℕ} (P : Kit α U D s t)

def Calibrated (assign : Box → Ticket → U) (K : Arity) (f : ℕ → Job)
    (time : ℕ) (hidden : Latent) (q : ℕ) :=
  ∀ h, (f q).d ≤ h → ∀ L new old amount receipt,
  P.choose (f q) (P.request q L new old amount receipt) h =
    assign ((f q).box h) (ticketFor K f time hidden q L new old amount receipt)

variable {P} {K : Arity} {H q n time : ℕ} {f : ℕ → Job} {hidden : Latent}
  {v : ℕ → Virtual P.State Entry} {b : ℕ → D} {assign : Box → Ticket → U}

theorem delay_eq (lag : ℕ) :
    delayed f q lag (if lag ≤ q then Device.written f time v (q-lag) else 0)
      = Device.atLag f time v q lag := by
  unfold delayed Device.atLag
  split <;> rfl

theorem demand_page :
    updates f q (Device.written f time v q)
      (if 2 ≤ q then Device.written f time v (q-2) else 0)
      ((P.device K H).credit H f v q 2)
      (if 3 ≤ q then Device.written f time v (q-3) else 0) =
    (P.device K H).demand H f time v q := by
  unfold updates Device.demand plan
  rw [delay_eq,delay_eq,Device.pages]
  rfl

theorem assigned (Q : P.Calibrated assign K f time hidden q)
    (T : (P.device K H).Trace H f time v K n b) (qn : q<n)
    {h : ℕ} (lo : (f q).d≤h) :
    P.choose (f q) (b q) h = assign ((f q).box h)
      (wanted (time+q) (f q) K hidden (v q).raw.val.light ((P.device K H).demand H f time v q)) := by
  rw [T.online_command qn]
  unfold Device.actual
  have e := Q h lo (P.info (f q) (v q).raw) (Device.written f time v q)
    (if 2 ≤ q then Device.written f time v (q-2) else 0)
    ((P.device K H).credit H f v q 2) (if 3 ≤ q then Device.written f time v (q-3) else 0)
  unfold ticketFor at e
  rw [demand_page] at e
  have l : ∀ i : Lamp, i.height ≤ (f q).d → P.info (f q) (v q).raw i = (v q).raw.val.light i := by
    intro i hi
    simp only [info,ite_eq_left hi]
  rw [wanted_low _ _ _ _ _ l] at e
  exact e

end
end Barrier.Kit

