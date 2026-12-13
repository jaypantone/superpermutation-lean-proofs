import Triad.Segments

/-! Even for a job that is never run, the physical box alone
determines its chronological key. Final kinds go after every tree box. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {U : Type} {g s t i j k h : ℕ} {x y z : Box} {u v : U}
  {a b : Fin g} {l m : Site s t} {S : Finset (Patch U s t)}
  {n : Patch U s t → ℕ} {f : Flags g} {r q : Patch U s t} {p w : Job}

def slot (z : Box) := if z.level=z.height ∧ z.kind<2 then z.kind else 3+(4*z.level+z.kind)

def key (z : Box) : Key := fun i => ⟨z.address i,if z.height < i then 2 else slot z⟩

theorem key_eq (e : p.d≤h) : key (p.box h)=p.key h := by
  funext i
  unfold key Job.key
  have a : (p.box h).address i=if h≤ i then p.addr i else 0 := by
    change (if h≤ i ∧ p.d≤ i then p.addr i else 0)=_
    split_ifs <;> omega
  rw [a]
  rfl

def prior (z y : Box) :=
  if z.kind<4 then if y.kind<4 then Before (key z) (key y) else True else z.kind<y.kind

theorem prior_irrefl (x : Box) : ¬prior x x := by
  unfold prior
  split_ifs <;> first | exact Before.irrefl | omega

theorem prior_trans (x y z : Box) (a : prior x y) (b : prior y z) : prior x z := by
  unfold prior at *
  split_ifs at * <;> first | omega | exact a.trans b

def index (l : Site s t) := l.1.level.val*t+l.2.val

theorem index_lt (l : Site s t) : index l<s*t :=
  lt_of_lt_of_eq (serial (g:=0) l.1.level.isLt l.2.isLt) (Nat.add_zero _)

theorem index_level (p : l.1.level<m.1.level) : index l < index m := serial p l.2.isLt

theorem index_next {d : Block s} {r q : Fin t} (e : r<q) : index (d,r) < index (d,q) :=
  Nat.add_lt_add_left e _

def byBox (r q : Patch U s t) := prior r.1 q.1
def origin (S : Finset (Patch U s t)) (r : Patch U s t) :=
  rankOf S byBox r * (s*t) + index r.2.2

theorem earlier_box (p : r∈S) (e : prior r.1 q.1) : origin S r<origin S q :=
  serial (ranked (p:=byBox) (fun x => prior_irrefl x.1) (fun a b c => prior_trans a.1 b.1 c.1) p e)
    (index_lt _)

theorem earlier_index (e : index l < index m) : origin S (z,u,l)<origin S (z,v,m) :=
  Nat.add_lt_add_left e _

end
end Barrier.Lift.Layout

