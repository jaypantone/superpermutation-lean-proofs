import Triad.Spool
import Triad.Guesser

/-! The two predictions needed by the flush at the root admit a
particularly simple readout. One is zero, and the other is constant
over the table, read from the mass in the last S box. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
open scoped Classical

theorem at_top (x : Grades) (H r : ℕ) (b : Prop) :
    forecast x H H r b=H := le_antisymm (seek_bound le_rfl _) (seek_spec _ _ _).1

theorem top_test {x : Grades} {m : Mass} {H : ℕ} (ok : 4 ≤ x H) :
    tests x m H H = fun _ => (m H,1) := by
  funext i
  have eq : hit x H H (i.val+2)=H :=
    le_antisymm (seek_bound le_rfl _) (seek_spec _ _ _).1
  have l : i.val+2 ≤ x H := by omega
  simp [tests,signal,eq,strength,l]

structure Final (K : Arity) (H : ℕ) (p : Job) : Prop where
  root : p.d=H
  step : p.op=3
  last : p.a+1=K p.d

namespace Final
variable {K : Arity} {H : ℕ} {p r : Job}

theorem terminal (a : Final K H p) (l : Legal K H p) :
    guide K H p H = none := by
  have eq : p.b=H := by
    have := l.high
    have := l.last
    have := l.first
    have := a.root
    omega
  rw [congrArg (guide K H p) eq.symm]
  change chooseNext K H p = none
  unfold chooseNext
  split
  · next h =>
      obtain ⟨r,s,u⟩ := h
      have h := s.rule
      unfold Rule at h
      have := a.root
      have := a.step
      have := a.last
      have := u.first
      have := u.last
      have := u.high
      omega
  rfl

theorem previous (a : Final K H r) (e : Next K p r) :
    p.op=2 ∧ p.d=H := by
  have h := e.rule
  have := a.root
  have := a.step
  unfold Rule at h
  omega

end Final

namespace Device.Trace
variable {W C A : Type*} {D : Device W C A} {K : Arity} {H n p time : ℕ}
  {f : ℕ → Job} {v : ℕ → Virtual W Entry} {u : ℕ → C}
  (T : D.Trace H f time v K n u)
include T

theorem last_signal (endjob : Final K H (f p)) (pn : p<n) (g : D.guess=guide K H) :
    D.sent H f v p = 0 := by
  have l := T.walk.legal p pn
  have top : (f p).g=H := by
    have := endjob.root
    have := l.first
    have := l.last
    have := l.high
    omega
  funext i b
  simp only [sent,message,prediction,top,at_top,lookup,g,endjob.terminal l]
  rfl

theorem penultimate (endjob : Final K H (f (p+1))) (pn : p+1<n)
    (g : D.guess=guide K H) :
    D.sent H f v p = fun _ _ _ =>
      (D.mass (v (p+2)).raw ((f (p+1)).box H)-1,1) := by
  have l := T.walk.legal p (by omega)
  have l' := T.walk.legal (p+1) pn
  have prior := endjob.previous (T.walk.next _ pn)
  have st : (f p).g=H ∧ (f p).b=H := by
    have := l.first
    have := l.last
    have := l.high
    omega
  have hi : (f (p+1)).g=H := by
    have := l'.first
    have := l'.last
    have := l'.high
    have := endjob.root
    omega
  have eq := T.true_answer g pn
  have ok : 4 ≤ (D.rawSheet f v (p+1)).grade H :=
    Nat.le_trans (by decide : 4≤8) (T.top pn)
  rw [st.2,hi,top_test ok] at eq
  obtain ⟨k,lo,up,e⟩ := T.change pn
  have bound := l'.high
  have kh : k=H := by omega
  subst k
  have add := (T.law.update _ _ _ _ _ e).2.2
  funext i b
  simp only [sent,message,prediction,st.1,at_top,eq,add,add_sub_cancel_right]
  rfl

end Device.Trace
end
end Barrier

