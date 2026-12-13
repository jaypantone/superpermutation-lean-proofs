import Triad.Clear
import Triad.Ticket

/-! All ledger observations during the final stretch depend only
on the residue of the time. A collision may originate from trees
of different lengths. -/
namespace Barrier.Ledger
noncomputable section
open Marker
variable {H t s i : ℕ} {x y : Store} {d : Demand} {R : File} {mu : Digit}

theorem Apply.periodic (u : Apply t x y d) (e : t%64=s%64) : Apply s x y d := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k
    have h := u.slots.logs k
    simpa only [Copies.logs,Write.logs,show (t+1+3)%4=(s+1+3)%4 by omega,
      show (t+1+2)%4=(s+1+2)%4 by omega,show (t+3)%4=(s+3)%4 by omega,
      show (t+2)%4=(s+2)%4 by omega,show t%4=s%4 by omega] using h
  · intro k
    have h := u.slots.receipts k
    simpa only [Copies.receipts,Write.receipts,show (t+1+1)%4=(s+1+1)%4 by omega,
      show (t+1)%4=(s+1)%4 by omega,show (t+2)%4=(s+2)%4 by omega] using h
  rw [u.file,payment_time e d]

theorem obtain_clock (R : File) (e : t%64=s%64) (k : ℕ) :
    obtainAt R t k=obtainAt R s k := by rw [obtainAt,obtainAt,e]

theorem bill_clock (H : ℕ) (R : File) (mu : Digit) (i : ℕ) (e : t%64=s%64) :
    bill H t R mu i=bill H s R mu i := by
  have h : drains H t R i=drains H s R i := by
    induction i with
    | zero =>
      simp only [drains,finalPage,obtain_clock R (show (t+63)%64=(s+63)%64 by omega),
        obtain_clock R (show (t+62)%64=(s+62)%64 by omega),
        obtain_clock R (show (t+61)%64=(s+61)%64 by omega)]
    | succ i a => rw [drains,a,drains]
  rw [bill,bill,h]

theorem Store.periodic (x : Store) (e : t%64=s%64) : x.view t=x.view s := by
  have h (r : Record) (k : ℕ) : overlay (t+k) r=overlay (s+k) r := by
    funext R
    cases r with
    | none => rfl
    | some p => simp only [overlay,index,show (t+k)%64=(s+k)%64 by omega]
  rw [Store.view,Store.view,h,h]

theorem Stage.read (a : Stage H t R mu i x) (u : Apply (t+i) x y d)
    (ok : y.agrees (t+i+1)) (no : d.page.fresh=none) :
    y.view (t+i+1)=R ∧ Kit.EquivalentPayment (t+i) d (bill H t R mu i) := by
  obtain ⟨p,q,_⟩ := a.forced u ok no
  rw [u.file_view ok,no,overlay,a.view]
  exact ⟨rfl,p,q⟩

theorem Stage.shared {R' : File} {z : Store} {w : Demand} (a : Stage H t R mu i x)
    (b : Stage H s R' mu i z) (u : Apply (t+i) x y d)
    (v : Apply (s+i) z y w) (ok : y.agrees (s+i+1)) (no : d.page.fresh=none)
    (e : t%64=s%64) :
    R=R' ∧ Kit.EquivalentPayment (t+i) d (bill H s R' mu i) := by
  have es : (s+i)%64=(t+i)%64 := by omega
  have same := u.same_view (v.periodic es)
  rw [a.view,Store.periodic z es.symm,b.view] at same
  subst R'
  have ok' : y.agrees (t+i+1) := by
    intro n r
    simpa only [index,show (s+i+1+61)%64=(t+i+1+61)%64 by omega] using ok n r
  rw [← bill_clock H R mu i e]
  exact ⟨rfl,(a.read u ok' no).2⟩

end
end Barrier.Ledger

