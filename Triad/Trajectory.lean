import Triad.Decoder

/-! A complete list of the virtual states along a tree prefix. The
materialized trajectory is convenient for comparing old records and
for stating the chronological (non-decoded) algorithm. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
open scoped Classical
universe u v w

namespace Program
variable {W : Type u} {C : Type v} {I : Type w} {P : Program W I C}
  {n : ℕ} {x y : Virtual W I}

theorem Path.list (a : P.Path n x y) :
    ∃ v : ℕ → Virtual W I, v 0 = x ∧ v n = y ∧
      ∀ q, q < n → P.Step q (v q) (v (q+1)) := by
  induction n generalizing y with
  | zero => exact ⟨fun _ => x,rfl,a.2,fun _ l => by omega⟩
  | succ n ih =>
    obtain ⟨z,p,e⟩ := a
    obtain ⟨t,u,k,b⟩ := ih p
    refine ⟨Function.update t (n+1) y,?_,by simp,?_⟩
    · rw [Function.update_of_ne (by omega : 0 ≠ n+1),u]
    intro q l
    rw [Function.update_of_ne (by omega : q ≠ n+1)]
    by_cases eq : q=n
    · subst q
      rw [Function.update_self,k]
      exact e
    rw [Function.update_of_ne (by omega : q+1 ≠ n+1)]
    exact b _ (by omega)

end Program

namespace Device
variable {W : Type u} {C : Type v} {A : Type w}
variable (D : Device W C A) (H : ℕ) (f : ℕ → Job) (time : ℕ)
variable (v : ℕ → Virtual W Entry)

def cmd (q : ℕ) : C := (D.query H f time q (v q).raw (v (q+1)).R).read

def rawSheet (q : ℕ) : Sheet := D.sheet (f q) (v q).raw
def sent (q : ℕ) : Message := D.message H (f q) (v q).raw
def written (q : ℕ) : Message := (v (q+1)).R (key f time q)

def actual (q : ℕ) : C :=
  D.request q (D.info (f q) (v q).raw) (written f time v q)
    (if 2 ≤ q then written f time v (q-2) else 0)
    (if 2 ≤ q then D.sent H f v (q-2) else 0)
    (if 3 ≤ q then written f time v (q-3) else 0)

structure Trace (K : Arity) (n : ℕ) (u : ℕ → C) : Prop where
  law : D.Laws K H
  walk : Walk K H n f
  root : Root H f
  step : ∀ q, q < n → (D.layout H f).Cut q (v q).raw ∧
    (D.layout H f).Cut (q+1) (v (q+1)).raw ∧ (v (q+1)).R = (D.program H f time).record q (v q) ∧
    (D.layout H f).Fire q (u q) (v q).raw (v (q+1)).raw
  choice : ∀ q, q < n → u q = D.cmd H f time v q ∨ u q = D.actual H f time v q
  cap : ∀ z : Box, Device.Required f H n z → 8 ≤ D.grade (v 0).raw z

namespace Trace
variable {D H f time v} {K : Arity} {n p q k i h : ℕ}
  {u : ℕ → C} (T : D.Trace H f time v K n u)
include T

theorem record (qn : q < n) :
    (v (q+1)).R = Function.update (v q).R (key f time q)
      ((v q).R (key f time q) + D.sent H f v q) := by
  rw [(T.step q qn).2.2.1]
  unfold Program.record
  rw [Subsingleton.elim (fun a b : Entry => Classical.propDecidable (a=b)) (inferInstance : DecidableEq Entry)]
  rfl

theorem value (qn : q < n) :
    written f time v q = (v q).R (key f time q) + D.sent H f v q := by
  unfold written
  rw [T.record qn,Function.update_self]

theorem record_until (win : Window K H n f i q) (ip : i ≤ p+3)
    (pt : p < k) (kq : k ≤ q+1) :
    (v k).R (key f time p) = written f time v p := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : p=k
    · subst k; rfl
    have := win.hi
    rw [T.record (by omega : k<n),Function.update_of_ne (win.separate ip (by omega : p<k)
      (by omega) time)]
    exact ih (by omega) (by omega)

theorem selected (qn : q < n) :
    ∃ k, (D.layout H f).At q (u q) k (v q).raw (v (q+1)).raw := (T.step q qn).2.2.2

theorem change (qn : q < n) :
    ∃ h, (f q).g ≤ h ∧ h ≤ (f q).b ∧
      D.edge (f q) (u q) h (v q).raw (v (q+1)).raw := by
  obtain ⟨k,a⟩ := T.selected qn
  exact ⟨k,a.lo,a.le_bound (T.law.good T.walk qn) (T.step q qn).2.1,a.chosen⟩

theorem top (qn : q < n) : 8 ≤ D.grade (v q).raw ((f q).box H) := by
  suffices ∀ j, j ≤ q → 8 ≤ D.grade (v j).raw ((f q).box H) from this _ le_rfl
  intro j l
  induction j with
  | zero => exact T.cap _ ⟨q,qn,rfl⟩
  | succ j ih =>
    obtain ⟨t,a,b,e⟩ := T.change (q:=j) (by omega)
    rw [← (T.law.away _ _ _ _ _ e _ (T.walk.fresh l qn a b (t:=H)).symm).1]
    exact ih (by omega)

theorem after_top (qn : q < n) : 7 ≤ D.grade (v (q+1)).raw ((f q).box H) := by
  obtain ⟨h,_,_,a⟩ := T.change qn
  have := T.top qn
  by_cases eq : H=h
  · subst h
    have := (T.law.update _ _ _ _ _ a).2.1
    omega
  have ne : (f q).box H ≠ (f q).box h := fun b => eq (congrArg Box.height b)
  rw [← (T.law.away _ _ _ _ _ a _ ne).1]
  omega

end Trace
end Device
end
end Barrier


