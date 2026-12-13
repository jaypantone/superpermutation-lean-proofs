import Triad.Location
import Triad.Guesser

/-! Canonical address data and memory of the return index in W.
Given the barriers up to a cut, all data of the outgoing job except
its own barrier are determined. -/
namespace Barrier.Timeline
open Job

def Job.bare (p : Job) := {p with b:=0}

def Job.normal (H : ℕ) (p : Job) :=
  ∀ i, i < p.d ∨ H < i → p.addr i = 0

structure Script (K : Arity) (H n : ℕ) (f : ℕ → Job) : Prop extends Walk K H n f where
  root : Root H f
  child : (f 0).a = 0
  zero : (f 0).r = 0
  normal : ∀ i, i<n → (f i).normal H
  memory : ∀ i, i+1 < n → (f (i+1)).op ≠ 2 →
    (f (i+1)).r = if (f (i+1)).op=3 then (f i).r else 0

variable {K : Arity} {H n m i j q : ℕ} {f g : ℕ → Job} {p r : Job}

theorem Job.bare_eq (d : p.d=r.d) (op : p.op=r.op) (t : p.r=r.r) (s : p.g=r.g)
    (a : p.addr=r.addr) : p.bare=r.bare := by
  simp only [Job.bare,d,op,t,s,a]

theorem Job.full (e : p.bare=r.bare) (u : p.b=r.b) : p=r := by
  have v := congrArg (fun z : Job => {z with b:=p.b}) e
  exact v.trans (show {r.bare with b:=p.b}=r by rw [u]; rfl)

namespace Script

theorem initial (a : Script K H n f) (w : Script K H m g) (nz : 0<n) (mz : 0<m) :
    (f 0).bare = (g 0).bare := by
  obtain ⟨d,s⟩ := a.root
  obtain ⟨u,v⟩ := w.root
  have l := a.legal _ nz
  have k := w.legal _ mz
  refine Job.bare_eq (by omega) (by omega) (a.zero.trans w.zero.symm) ?_ ?_
  · have := l.first
    have := l.last
    have := l.high
    have := k.first
    have := k.last
    have := k.high
    omega
  funext t
  by_cases e : t=H
  · subst t
    have h := a.child.trans w.child.symm
    simpa only [Job.a,d,u] using h
  rw [a.normal _ nz t (by omega),w.normal _ mz t (by omega)]

theorem successor (a : Script K H n f) (w : Script K H m g) (it : i+1<n)
    (jt : j+1<m) (e : f i=g j) : (f (i+1)).bare = (g (j+1)).bare := by
  have b := a.next _ it
  have c := w.next _ jt
  rw [← e] at c
  obtain ⟨d,s,boxes⟩ := b.specific c
  have eq := congrFun boxes 0
  have op : (f (i+1)).op=(g (j+1)).op := congrArg Box.kind eq
  refine Job.bare_eq d op ?_ s ?_
  · by_cases ru : (f (i+1)).op=2
    · have t := congrArg Box.terminal eq
      simpa only [Job.box,← op,ru,ite_true] using t
    rw [a.memory i it ru,w.memory j jt (by omega),op,e]
  funext t
  by_cases ht : t < (f (i+1)).d
  · rw [a.normal _ it t (by omega),w.normal _ jt t (by omega)]
  have u := congrFun (congrArg Box.address eq) t
  simpa only [Job.box,← d,Nat.zero_le,show (f (i+1)).d ≤ t by omega,
    and_self,ite_true] using u

theorem source_first (a : Script K H n f) (l : i<n)
    (e : (f i).source=(f 0).source) : i=0 := by
  cases i with
  | zero => rfl
  | succ i =>
    have legal := a.legal i (by omega)
    exact (root_ne legal a.root.1 a.root.2 a.child ((a.next i l).joined legal |>.trans e)).elim

theorem places (a : Script K H n f) (l : i<j) (jn : j<n) :
    (f i).source ≠ (f j).source := by
  intro e
  cases i with
  | zero => have := a.source_first jn e.symm; omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have a1 := (a.next i (by omega)).joined (a.legal i (by omega))
      have a2 := (a.next j jn).joined (a.legal j (by omega))
      exact a.toWalk.distinct (show i<j by omega) (by omega)
        (a1.trans (e.trans a2.symm))

end Script
end Barrier.Timeline

