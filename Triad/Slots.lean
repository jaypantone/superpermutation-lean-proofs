import Triad.RecordCode

/-! The four record and four receipt streams, indexed by time modulo
four. This checks actual affine differences, including arbitrary candidate
increments unrelated to either history. -/
namespace Barrier.Ledger
noncomputable section

structure Copies where
  recent : Record
  due : Record
  receipt : Record

structure Write where
  fresh : Record
  retire : Record
  erase : Record

def Copies.logs (x : Copies) (t i : ℕ) : Stream :=
  if i = (t+3)%4 then code x.recent else if i = (t+2)%4 then code x.due else 0

def Copies.receipts (x : Copies) (t i : ℕ) : Stream :=
  if i = (t+1)%4 then code x.receipt else 0

def Write.logs (w : Write) (t i : ℕ) : Stream :=
  if i = t%4 then code w.fresh else if i = (t+2)%4 then -code w.retire else 0

def Write.receipts (w : Write) (t i : ℕ) : Stream :=
  if i = (t+2)%4 then code w.retire else if i = (t+1)%4 then -code w.erase else 0

structure Added (t : ℕ) (x y : Copies) (w : Write) : Prop where
  logs : ∀ i, y.logs (t+1) i = x.logs t i + w.logs t i
  receipts : ∀ i, y.receipts (t+1) i = x.receipts t i + w.receipts t i

structure Shift (x y : Copies) (w : Write) : Prop where
  new : w.fresh = y.recent
  same : x.recent = y.due
  retired : w.retire = x.due
  carried : w.retire = y.receipt
  erased : w.erase = x.receipt

variable {t : ℕ} {x y z : Copies} {w u : Write}

private theorem equal_code {a b : Record} (e : 0 = code a + -code b) : a=b :=
  code_injective (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact e.symm))

theorem Added.read (a : Added t x y w) : Shift x y w := by
  have f := a.logs (t%4)
  have l := a.logs ((t+3)%4)
  have d := a.logs ((t+2)%4)
  have c := a.receipts ((t+2)%4)
  have e := a.receipts ((t+1)%4)
  have r : (t+1+3)%4=t%4 := by omega
  have s : (t+1+2)%4=(t+3)%4 := by omega
  have v : (t+1+1)%4=(t+2)%4 := by omega
  have u : t%4 ≠ (t+3)%4 := by omega
  have m : t%4 ≠ (t+2)%4 := by omega
  have n : (t+2)%4 ≠ (t+3)%4 := by omega
  have p : (t+2)%4 ≠ (t+1)%4 := by omega
  simp only [Copies.logs,Copies.receipts,Write.logs,Write.receipts,r,s,v,
    ite_eq_right u,ite_eq_right m,ite_eq_right n,ite_eq_right p,
    ite_eq_right u.symm,ite_eq_right m.symm,ite_eq_right n.symm,ite_eq_right p.symm,
    ite_true,add_zero,zero_add] at f l d c e
  exact ⟨code_injective f.symm,code_injective l.symm,(equal_code d).symm,
    code_injective c.symm,(equal_code e).symm⟩

theorem Shift.added (s : Shift x y w) (t : ℕ) : Added t x y w := by
  constructor <;> intro i <;>
    simp only [Copies.logs,Copies.receipts,Write.logs,Write.receipts,
      s.new,s.same,s.retired,s.erased,← s.carried,
      show (t+1+3)%4=t%4 by omega,show (t+1+2)%4=(t+3)%4 by omega,
      show (t+1+1)%4=(t+2)%4 by omega] <;>
    split_ifs <;> first | omega | simp_all

theorem Added.shared (a : Added t x y w) (b : Added t z y u) :
    x.recent=z.recent ∧ x.due=z.due ∧ w.fresh=u.fresh ∧ w.retire=u.retire := by
  obtain ⟨m,n,p,r,_⟩ := a.read
  obtain ⟨h,i,j,k,_⟩ := b.read
  exact ⟨n.trans i.symm,p.symm.trans (r.trans (k.symm.trans j)),m.trans h.symm,r.trans k.symm⟩

end
end Barrier.Ledger

