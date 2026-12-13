import Triad.RootTail

/-! Canonical local readout for every final job. It remains available
after the copies have been erased, without any seed or replay. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Ledger
set_option synthInstance.maxSize 1024

structure ClosedPage (H t : ℕ) (R : File) (mu : Digit) (x : Store) : Prop where
  physical : Correct x t 0 (amountAt mu)
  view : x.view t = R
  page : x.page = finalPage H t R

theorem Device.Trace.finish {W C A : Type*} {D : Device W C A} {K : Arity}
    {H p time : ℕ} {f : ℕ → Job} {v : ℕ → Virtual W Entry} {u : ℕ → C}
    (T : D.Trace H f time v K (p+1) u) (z : Final K H (f p))
    (gd : D.guess=guide K H) :
    ClosedPage H (time+(p+1)) (v (p+1)).R (D.mass (v (p+1)).raw ((f p).box H))
      (D.spool H f time v (p+1)) := by
  obtain ⟨lo,u,d⟩ := z.levels T.walk T.root
  obtain ⟨a,b⟩ := T.physical le_rfl
  refine ⟨?_,b,?_⟩
  · have e : Final K H (f (p-1+1)) := by rwa [Nat.sub_add_cancel (by omega : 1≤p)]
    have w := T.penultimate e (by omega) gd
    rw [show p-1+2=p+1 by omega,show p-1+1=p by omega] at w
    simp only [Device.credit,show 1≤p+1 by omega,show 2≤p+1 by omega,ite_true,
      Nat.add_sub_cancel,show p+1-2=p-1 by omega,T.last_signal z (Nat.lt_succ_self _) gd,w] at a
    exact a
  rw [Device.pages]
  have triple {a b c d e f : Record} (x : a=d) (y : b=e) (z : c=f) :
      Copies.mk a b c=Copies.mk d e f := by rw [x,y,z]
  exact triple
    (T.recover (j:=H) (r:=1) (by omega) (by decide) (by decide) (by simpa using z.root))
    (T.recover (j:=H) (r:=2) (by omega) (by decide) (by decide) (by
      rw [show p+1-2=p-1 by omega]; exact u))
    (T.recover (j:=third H) (r:=3) (by omega) (by decide) (by decide) (by
      rw [show p+1-3=p-2 by omega]; exact d))

namespace Ledger

def slip (p : Copies) : Copies := ⟨none,p.recent,p.due⟩
def drains (H t : ℕ) (R : File) : ℕ → Copies
  | 0 => finalPage H t R
  | i+1 => slip (drains H t R i)

def pay (mu : Digit) (i : ℕ) := if i=0 then amountAt mu else 0
def bill (H t : ℕ) (R : File) (mu : Digit) (i : ℕ) : Demand :=
  let p := drains H t R i
  ⟨⟨none,p.due,p.receipt⟩,pay mu i⟩

def retire (x : Store) (t : ℕ) (mu : Digit) : ℕ → Store
  | 0 => x
  | i+1 => next (retire x t mu i) (t+i) none (pay mu i)

structure Stage (H t : ℕ) (R : File) (mu : Digit) (i : ℕ) (x : Store) : Prop where
  physical : Correct x (t+i) 0 (pay mu i)
  view : x.view (t+i)=R
  page : x.page=drains H t R i

variable {H t i : ℕ} {R : File} {mu : Digit} {x y : Store}

theorem Stage.step (a : Stage H t R mu i x) :
    Stage H t R mu (i+1) (next x (t+i) none (pay mu i)) := by
  have f : Pending x.R (t+i) none 0 := fun _ e => by contradiction
  exact ⟨a.physical.step f,(a.physical.apply f).trans a.view,congrArg slip a.page⟩

theorem Stage.change (a : Stage H t R mu i x) :
    Apply (t+i) x (next x (t+i) none (pay mu i)) (bill H t R mu i) := by
  simp only [bill,← a.page]
  exact move x (t+i) none (pay mu i)

theorem Stage.forced (a : Stage H t R mu i x) {w : Demand}
    (p : Apply (t+i) x y w) (ok : y.agrees (t+i+1)) (no : w.page.fresh=none) :
    w.page = (bill H t R mu i).page ∧
    deposit (t+i+62) w.page.retire w.amount =
      deposit (t+i+62) (bill H t R mu i).page.retire (bill H t R mu i).amount ∧
    y=next x (t+i) none (pay mu i) := by
  simp only [bill,← a.page]
  exact a.physical.forced p ok no

end Ledger

namespace ClosedPage
variable {H t i : ℕ} {R : File} {mu : Digit} {x : Store}

theorem correct (a : ClosedPage H t R mu x) (i : ℕ) :
    Stage H t R mu i (retire x t mu i) := by
  induction i with
  | zero => exact ⟨a.physical,a.view,a.page⟩
  | succ i ih => exact ih.step

theorem clean (a : ClosedPage H t R mu x) {i : ℕ} (l : 3 ≤ i) :
    retire x t mu i=empty R := by
  induction i,l using Nat.le_induction with
  | base =>
    have e := a.physical.done
    rw [a.view] at e
    exact e
  | succ n _ ih =>
    rw [retire,ih]
    have e : R + (0 : File) = R := by simp
    exact congrArg (Store.mk ⟨none,none,none⟩) e

end ClosedPage
end
end Barrier

