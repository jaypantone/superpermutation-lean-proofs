import Triad.Last

/-! The last three entries of a completed tree file have known levels.
Even the receipt consumed by the first flush can be read directly from
time, the virtual file and the height. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Ledger

def third (H : ℕ) := max 1 (H-1)

theorem Final.levels {K : Arity} {H p : ℕ} {f : ℕ → Job}
    (z : Final K H (f p)) (a : Walk K H (p+1) f) (root : Root H f) :
    3 ≤ p ∧ (f (p-1)).d=H ∧ (f (p-2)).d=third H := by
  have first := root.2
  have s := z.step
  have lo : 0<p := by
    by_contra e
    rw [show p=0 by omega] at s
    omega
  have u := a.next (p-1) (by omega)
  rw [Nat.sub_add_cancel lo] at u
  obtain ⟨op,d⟩ := z.previous u
  have l : 1<p := by
    by_contra e
    rw [show p-1=0 by omega] at op
    omega
  have r := (a.next (p-2) (by omega)).rule
  rw [show p-2+1=p-1 by omega] at r
  have h := (a.legal (p-2) (by omega)).high
  have lev := (a.legal (p-2) (by omega)).level
  unfold Rule at r
  refine ⟨?_,d,?_⟩
  · by_contra e
    have nz : (f (p-2)).op ≠ 0 := by omega
    rw [show p-2=0 by omega] at nz
    contradiction
  unfold third
  omega

namespace Ledger

def obtainAt (R : File) (t j : ℕ) : Record := some ⟨j,R (t%64,j)⟩

def finalPage (H t : ℕ) (R : File) : Copies :=
  ⟨obtainAt R (t+63) H, obtainAt R (t+62) H, obtainAt R (t+61) (third H)⟩

def amountAt (mu : Digit) : Message := fun _ _ _ => (mu-1,1)

end Ledger

namespace Device.Trace
variable {W C A : Type*} {D : Device W C A} {K : Arity} {H n p time : ℕ}
  {f : ℕ → Job} {v : ℕ → Virtual W Entry} {u : ℕ → C}
  (T : D.Trace H f time v K n u)
include T

theorem recent_file {k : ℕ} (kn : k<n) (short : n≤k+3) :
    (v n).R (key f time k) = written f time v k := by
  obtain ⟨i,w⟩ := T.walk.has_window T.root.2 (show n-1<n by omega)
  have := w.lo
  exact T.record_until w (by omega) kn (by omega)

theorem recover {j r : ℕ} (l : r≤n) (b : 0<r) (h : r≤3) (d : (f (n-r)).d=j) :
    atLag f time v n r=obtainAt (v n).R (time+n+(64-r)) j := by
  unfold atLag obtainAt note
  rw [ite_eq_left l,← T.recent_file (k:=n-r) (by omega) (by omega)]
  simp only [key,Window.indexAt,d,show (time+(n-r))%64=(time+n+(64-r))%64 by omega]

end Device.Trace
end
end Barrier

