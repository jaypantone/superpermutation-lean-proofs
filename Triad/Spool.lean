import Triad.Advance
import Triad.TreeInverse

/-! Physical realization of a virtual tree trajectory. The arithmetic
is indexed by full job times, with wrap-around in both the entry key
and the four-slot storage. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Ledger
universe u v w

namespace Device
variable {W : Type u} {C : Type v} {A : Type w}
variable (D : Device W C A) (H : ℕ) (f : ℕ → Job) (time : ℕ)
  (v : ℕ → Virtual W Entry)

def note (q : ℕ) : Note := ⟨(f q).d,written f time v q⟩
def atLag (q lag : ℕ) : Record :=
  if lag ≤ q then some (note f time v (q-lag)) else none
def credit (q lag : ℕ) : Message := if lag ≤ q then D.sent H f v (q-lag) else 0

def spool : ℕ → Store
  | 0 => Ledger.empty (v 0).R
  | q+1 => Ledger.next (spool q) (time+q) (some (note f time v q)) (D.credit H f v q 2)

def demand (q : ℕ) : Demand :=
  plan (D.spool H f time v q) (some (note f time v q)) (D.credit H f v q 2)

theorem pages (q : ℕ) :
    (D.spool H f time v q).page =
      ⟨atLag f time v q 1, atLag f time v q 2, atLag f time v q 3⟩ := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [spool,Ledger.next,ih,atLag,Nat.add_sub_cancel,
      show 1 ≤ q+1 by omega,ite_true,show 2 ≤ q+1 ↔ 1 ≤ q by omega,
      show 3 ≤ q+1 ↔ 2 ≤ q by omega,show q+1-2=q-1 by omega,
      show q+1-3=q-2 by omega]

theorem add_demand (q : ℕ) :
    Apply (time+q) (D.spool H f time v q) (D.spool H f time v (q+1)) (D.demand H f time v q) :=
  move _ _ _ _

namespace Trace
variable {D H f time v} {K : Arity} {n q : ℕ} {u : ℕ → C}
  (T : D.Trace H f time v K n u)
include T

theorem physical (qn : q ≤ n) :
    Correct (D.spool H f time v q) (time+q) (D.credit H f v q 1) (D.credit H f v q 2) ∧
    (D.spool H f time v q).view (time+q) = (v q).R := by
  induction q with
  | zero => exact ⟨start _ _,rfl⟩
  | succ q ih =>
    obtain ⟨h,e⟩ := ih (by omega)
    have fresh : Pending (D.spool H f time v q).R (time+q)
        (some (note f time v q)) (D.sent H f v q) := by
      rintro m eq
      have ident := Option.some.inj eq
      subst m
      change (D.spool H f time v q).R ((time+q)%64,(f q).d) + _ = written f time v q
      rw [← Store.fresh,e,T.value qn]
      rfl
    have a := h.step fresh
    have b := h.apply fresh
    have c : D.credit H f v (q+1) 1 = D.sent H f v q := by simp [credit]
    have d : D.credit H f v (q+1) 2 = D.credit H f v q 1 := by
      simp only [credit,show 2 ≤ q+1 ↔ 1 ≤ q by omega,show q+1-2=q-1 by omega]
    rw [c,d,← Nat.add_assoc]
    refine ⟨a,?_⟩
    rw [spool,b,e,T.record qn]
    simp only [overlay,Ledger.index,note,T.value qn]
    rfl

theorem clears (qn : q ≤ n) :
    flush (D.spool H f time v q) (time+q) (D.credit H f v q 1) (D.credit H f v q 2)
      = Ledger.empty (v q).R := by
  obtain ⟨h,e⟩ := T.physical qn
  rw [h.done,e]

end Trace
end Device
end
end Barrier

