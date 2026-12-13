import Triad.Frozen

/-! Existence of the return on every edge entered in a completed
script. The argument only needs the height and kind at the end. -/
namespace Barrier.Timeline
open Job
variable {K : Arity} {H n i j k : ℕ} {f : Log} {p q : Job} {leaf : ℕ → ℕ}

theorem Job.Next.inside (e : Next K p q) (d : p.d≤j) (u : ¬(p.d=j ∧ p.op=3)) :
    q.d≤j ∧ ∀ a, j≤a → p.addr a=q.addr a := by
  have r := e.rule
  unfold Rule at r
  refine ⟨by omega,?_⟩
  intro a l
  by_cases gt : p.d < a ∨ q.d < a
  · exact e.above a gt
  have same : p.a=q.a := by omega
  simpa only [Job.a,show p.d=a by omega,show q.d=a by omega] using same

theorem Script.eventually (a : Script K H (n+1) f) (endjob : Final K H (f n))
    (hi : j≤H) (l : i ≤ n) (d : (f i).d≤j) :
    ∃ k, i ≤ k ∧ k≤n ∧ (f k).d=j ∧ (f k).op=3 ∧ ∀ r, j≤r → (f i).addr r=(f k).addr r := by
  induction l using Nat.decreasingInduction with
  | self =>
    have := endjob.root
    exact ⟨n,le_rfl,le_rfl,by omega,endjob.step,fun _ _ => rfl⟩
  | of_succ i l ih =>
    by_cases yes : (f i).d=j ∧ (f i).op=3
    · exact ⟨i,le_rfl,l.le,yes.1,yes.2,fun _ _ => rfl⟩
    obtain ⟨bound,same⟩ := (a.next i (by omega)).inside d yes
    obtain ⟨k,u,h,e,o,p⟩ := ih bound
    exact ⟨k,by omega,h,e,o,fun r t => (same r t).trans (p r t)⟩

structure Entered (f : Log) (n : ℕ) (leaf : ℕ → ℕ) (j k i : ℕ) : Prop where
  time : i ≤ n
  level : (f i).d=j
  down : (f i).op=0
  number : (f i).a=k
  path : Matches (f i) leaf j

theorem Entered.returns (v : Entered f n leaf j k i) (a : Script K H (n+1) f)
    (last : Final K H (f n)) :
    ∃ r, i ≤ r ∧ r≤n ∧ (f r).d=j ∧ (f r).op=3 ∧ (f r).a=k ∧ Matches (f r) leaf j := by
  have h := v.time
  have d := v.level
  have l := a.legal i (by omega)
  have := l.first
  have := l.last
  have := l.high
  obtain ⟨r,u,b,z,op,path⟩ := a.eventually last (by omega : j≤H) h d.le
  refine ⟨r,u,b,z,op,?_,fun s t => (path s t.le).symm.trans (v.path _ t)⟩
  rw [← v.number,Job.a,Job.a,d,z,path j le_rfl]

end Barrier.Timeline

