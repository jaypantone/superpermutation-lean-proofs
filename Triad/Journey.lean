import Triad.Sweep

/-! A whole tree and the ordered sequence of final turns. The
virtual state at any cut is uniquely determined by the start. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad
open scoped Classical

structure Journey {α U : Type} {s t : ℕ} (R : Rig α U s t) (K : Arity)
    (c : Config) (a : Setup R.static c) where
  start : R.StateAt
  n : ℕ
  f : Log
  v : ℕ → Virtual R.State Entry
  tree : R.Whole K c start n f v
  endgame : ℕ → R.StateAt
  joined : endgame 0=R.midway start (n+1) (v (n+1))
  step : ∀ i, i<length c.k → ∃ l, a.Step i l (endgame i) (endgame (i+1))

namespace Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

variable (J : Journey R K c a)

def size := J.n+1+length c.k
def mid := R.midway J.start (J.n+1) (J.v (J.n+1))
def lastBoard (i : ℕ) : R.State := (J.endgame i).raw
def board (i : ℕ) : R.State :=
  if i<J.n+1 then (J.v i).raw else J.lastBoard (i-(J.n+1))
def finish := R.display (J.endgame (length c.k)) (length c.k)
def sys := R.active K J.f J.start.time J.start.B c.H
def command := J.sys.actual c.H J.f J.start.time J.v
def account := J.sys.spool c.H J.f J.start.time J.v
def lastLog := J.account (J.n+1)
def page (i : ℕ) := retire J.lastLog J.mid.time (R.static.mass J.mid.raw c.root) i
def atTail (i : ℕ) := J.n+1+i

theorem length_bound : J.n+1<J.size := by unfold size length;omega
theorem long : 2≤J.size := by unfold size length;omega
theorem begin_at : J.board 0=J.start.raw := by
  rw [board,ite_eq_left (show 0<J.n+1 by omega),J.tree.start];rfl
theorem tail_at (i : ℕ) : J.board (J.n+1+i)=(J.endgame i).raw := by
  rw [board,ite_eq_right (show ¬J.n+1+i<J.n+1 by omega),Nat.add_sub_cancel_left];rfl

theorem tree_at (l : i≤J.n+1) : J.board i=(J.v i).raw := by
  rcases Nat.eq_or_lt_of_le l with rfl|u
  · have t := J.tail_at 0
    rw [Nat.add_zero,J.joined] at t
    exact t
  rw [board,ite_eq_left u]

theorem final_at : J.board J.size=J.finish.raw := J.tail_at _

theorem run (l : i≤length c.k) : a.Path J.mid i (J.endgame i) := by
  induction i with
  | zero => rw [J.joined];exact .start
  | succ i ih =>
    obtain ⟨_,p⟩ := J.step i l
    exact .step (ih (by omega)) p

theorem sweep : R.Sweep K c a J.start J.finish :=
  ⟨_,_,_,_,J.tree,J.run le_rfl,rfl⟩

theorem trace : J.sys.Trace c.H J.f J.start.time J.v K (J.n+1) J.command :=
  J.tree.tree.trace (covers K c)

theorem closed (r : c.K=K c.H) :
    ClosedPage c.H J.mid.time J.mid.R (R.static.mass J.mid.raw c.root) J.lastLog :=
  J.tree.finish r

theorem lawful (r : c.K=K c.H) (l : i≤length c.k) :
    Setup.lawful c i (J.endgame i) (J.page i) := (J.run l).physical (J.closed r)

variable {J}
theorem equal (e : J.start=Q.start) :
    J.n=Q.n ∧ J.size=Q.size ∧ ∀ i, i≤J.size → J.board i=Q.board i := by
  have t := Q.tree
  rw [←e] at t
  obtain ⟨n,_,v⟩ := J.tree.same t
  have join : J.mid=Q.mid := by
    unfold mid;rw [←e];exact J.tree.endpoint t
  refine ⟨n,by rw [size,size,n],?_⟩
  intro i l
  rcases le_total i (J.n+1) with w|w
  · rw [J.tree_at w,Q.tree_at (by omega),v _ w]
  unfold size at l
  have b := J.run (show i-(J.n+1)≤length c.k by omega)
  rw [join] at b
  rw [board,board,ite_eq_right (by omega : ¬i<J.n+1),ite_eq_right (by omega : ¬i<Q.n+1)]
  rw [←n,lastBoard,lastBoard,b.forward (Q.run (by omega))]

end Journey
end
end Barrier.Rig

