import Triad.GapRange

/-! Realization of one run on an actual full stationary gap vector. -/
namespace Barrier.Lift
open Passage Assemble
variable {α : Type} {g : ℕ}

structure Trip (α : Type) (g : ℕ) where
  A : Plan α g
  W : Gaps α g
  x : α
  i : Fin g
  j : Fin g
  fromPair : Pair α
  toPair : Pair α

namespace Trip

variable {T : Trip α g} {I G : α→Bool} {o : α}

def D (T : Trip α g) := word T.A T.W
def m (T : Trip α g) := T.D.length
def origin (T : Trip α g) := offset T.A T.W T.i T.fromPair.d
def goal (T : Trip α g) := offset T.A T.W T.j T.toPair.d
def cut (T : Trip α g) := offset T.A T.W T.j T.toPair.e
def advance (T : Trip α g) := Function.update T.W T.j (T.toPair.rotate T.x).text
def beginAt (T : Trip α g) := base T.D T.x T.origin
def endAt (T : Trip α g) := base (word T.A T.advance) T.toPair.a T.goal
def P (T : Trip α g) := left T.A T.W T.j++T.toPair.p
def Q (T : Trip α g) := T.toPair.q++right T.A T.W T.j
def mark (T : Trip α g) := T.m-T.origin
def nextMark (T : Trip α g) := T.m-T.goal
def fee (T : Trip α g) := 2*(T.toPair.r.length+1)
def wrap (T : Trip α g) := if T.j<T.i then 1 else 0

structure Valid (G I : α→Bool) (o : α) (T : Trip α g) : Prop where
  clean : Clean G T.A T.W
  root : rooted o T.D
  nodup : ready T.D T.x
  mobile : I T.x=true
  fresh : G T.x=false
  source : T.fromPair.Fits I (T.W T.i)
  target : T.toPair.Fits I (T.W T.j)
  diff : T.i≠T.j

theorem initial (T : Trip α g) : first T.P=T.goal := by
  simp [first,P,goal,Pair.d,offset,Nat.add_assoc]
theorem final (T : Trip α g) : second T.P T.toPair.r=T.cut := by
  simp [second,P,cut,Pair.e,offset,Nat.add_assoc]
theorem finish (T : Trip α g) :
    frame T.P T.toPair.b T.toPair.r T.x T.Q=word T.A T.advance := by
  simp [advance,replace,P,Q,Pair.rotate,Pair.text,frame]

namespace Valid
variable (h : T.Valid G I o)
include h

theorem start :
    frame T.P T.toPair.a T.toPair.r T.toPair.b T.Q=T.D := by
  rw [D,pieces _ _ T.j]
  simp [h.target.eq,P,Q,frame,Pair.text]

theorem left_root : rooted o T.P :=
  (show rooted o (frame T.P T.toPair.a T.toPair.r T.toPair.b T.Q) by
    rw [h.start];exact h.root).start (by simp [P,left])

theorem positions : AtGap T.A T.W T.i T.origin ∧ AtGap T.A T.W T.j T.cut ∧
    AtGap T.A T.W T.j T.goal := ⟨h.source.first_at _,h.target.second_at _,h.target.first_at _⟩

theorem cost : T.origin≠T.cut ∧ T.mark≤T.m ∧ T.nextMark≤T.m := by
  obtain ⟨a,b,_⟩ := h.positions
  exact ⟨fun e => h.diff (le_antisymm (b.le a (ge_of_eq e)) (a.le b e.le)),
    Nat.sub_le _ _,Nat.sub_le _ _⟩

theorem forward :
    ∃ t, Walk T.beginAt t T.endAt ∧ t.Pairwise Different ∧ (t.map Prod.snd).sum=T.fee ∧
        T.m+T.mark+T.fee=t.length+T.nextMark+T.wrap*T.m ∧
        ∀ r∈t, Input T.P T.toPair.a T.toPair.r T.toPair.b T.x T.Q T.origin r := by
  obtain ⟨a,b,c⟩ := h.positions
  obtain ⟨t,u,l,q,d,r⟩ := arc (i:=T.origin) (R:=T.toPair.r) (a:=T.toPair.a)
    (b:=T.toPair.b) (x:=T.x) (Q:=T.Q) h.left_root
    (by rw [h.start];exact h.nodup) a.bounds.1 (by rw [h.start];exact a.bounds.2)
    (by rw [T.final];exact h.cost.1)
  rw [h.start,T.finish,T.initial] at u
  rw [h.start,T.initial,T.final] at l
  refine ⟨t,u,d,q,?_,r⟩
  have u₁ : T.origin≤T.m := a.bounds.2
  have u₂ : T.goal≤T.m := c.bounds.2
  have k : T.i<T.j ↔ T.cut<T.origin := gaps_cross a b h.diff
  have j := h.diff
  unfold mark nextMark fee wrap
  change _+_= _+_+(if _ then T.m else 0) at l
  split_ifs at * <;> simp only [zero_mul,one_mul] <;> omega

end Valid
end Trip
end Barrier.Lift

