import Triad.Connect

/-! The complete virtual sweep is an injection from the admissible
root states. Non-joining endpoints can occur only when a top grade is
deficient. Every closed trajectory has at least a counter period. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
variable {α U : Type*} {s t : ℕ} (R : Rig α U s t) (K : Arity) (c : Config)

def display (x : R.StateAt) (i : ℕ) : R.StateAt := {x with time:=(x.time+i)%64}

def Reach (a : Setup R.static c) (i : ℕ) (x y : R.StateAt) :=
  ∃ n f v z, R.Whole K c x n f v ∧
    a.Path (R.midway x (n+1) (v (n+1))) i z ∧ y=R.display z i

def Sweep (a : Setup R.static c) := R.Reach K c a (length c.k)

variable {R K c} {n m i : ℕ} {a : Setup R.static c} {x y v w : R.StateAt}

theorem display_eq (p : R.display x i=R.display y i) (a : x.time<64) (b : y.time<64) : x=y := by
  have e : (x.time+i)%64=(y.time+i)%64 := congrArg Frame.time p
  have f : x.time=y.time := by omega
  unfold display at p
  rw [f] at p
  cases x; cases y
  simp only [Frame.mk.injEq] at p
  obtain ⟨r,u,t,c,_⟩ := p
  congr

theorem Reach.forward (p : R.Reach K c a i x y) (q : R.Reach K c a i x v) : y=v := by
  obtain ⟨_,_,_,_,l,h,rfl⟩ := p
  obtain ⟨_,_,_,_,r,g,rfl⟩ := q
  rw [l.endpoint r] at h
  rw [h.forward g]

theorem Reach.reverse (p : R.Reach K c a i x y) (q : R.Reach K c a i v y) : x=v := by
  obtain ⟨n,f,z,b,l,h,d⟩ := p
  obtain ⟨m,k,u,o,r,g,e⟩ := q
  have eq : b=o := display_eq (d.symm.trans e)
    (by rw [h.data.2.2.1]; exact Nat.mod_lt _ (by decide))
    (by rw [g.data.2.2.1]; exact Nat.mod_lt _ (by decide))
  subst o
  exact (l.restore r (h.reverse g)).1

theorem Reach.counter (p : R.Reach K c a i x y) : y.clock=boundary c.A i x.clock := by
  obtain ⟨_,_,_,_,_,h,rfl⟩ := p
  exact h.data.2.2.2.1

theorem Sweep.unique (p : R.Sweep K c a x y) (q : R.Sweep K c a x v) : y=v := Reach.forward p q

theorem Sweep.inverse (p : R.Sweep K c a x y) (q : R.Sweep K c a v y) : x=v := Reach.reverse p q

theorem Sweep.tick (p : R.Sweep K c a x y) (l : x.clock<c.A^c.k) :
    y.clock=(x.clock+1)%(c.A^c.k) :=
  (Reach.counter p).trans (complete c.pos _ l)

theorem runs (a : Setup R.static c) (tree : Tree K c.H)
    (cap : R.cap (topBoxes K c) x.raw 8) (ct : x.time<64) (l : i≤length c.k) :
    ∃! y, R.Reach K c a i x y := by
  obtain ⟨n,f,v,h⟩ := whole_exists tree cap ct
  obtain ⟨z,p,_⟩ := a.run (R.midway x (n+1) (v (n+1))) l
    (fun k u => Nat.le_trans (by decide : 1≤8) (h.extras k (Nat.lt_of_lt_of_le u l)))
  have b : R.Reach K c a i x (R.display z i) := ⟨n,f,v,z,h,p,rfl⟩
  exact ⟨_,b,fun _ q => q.forward b⟩

theorem Sweep.endpoint_bad (p : R.Sweep K c a x y) (tree : Tree K c.H)
    (endpt : ¬∃ z, R.Sweep K c a y z) : ∃ b, topBoxes K c b ∧ R.static.grade y.raw b<8 := by
  have t : y.time<64 := by
    obtain ⟨_,_,_,_,_,_,rfl⟩ := p
    exact Nat.mod_lt _ (by decide)
  by_contra! ok
  exact endpt (runs a tree ok t (le_refl (length c.k))).exists

inductive Repeated (a : Setup R.static c) (K : Arity) (x : R.StateAt) : ℕ → R.StateAt → Prop
  | nil : Repeated a K x 0 x
  | cons {i : ℕ} {y z : R.StateAt} : Repeated a K x i y → R.Sweep K c a y z → Repeated a K x (i+1) z

theorem Repeated.count (p : Repeated a K x i y) :
    y.clock=Clock.circuit c.A c.k x.clock i := by
  induction p with
  | nil => rfl
  | cons p u ih =>
    rw [Reach.counter u,Clock.circuit,← ih,boundary,show (length c.k-3)/2=c.k by unfold length; omega]

theorem Repeated.long (p : Repeated a K x i x) (pos : 0< i)
    (l : x.clock<c.A^c.k) : c.A^c.k≤ i :=
  Clock.period c.pos l pos p.count.symm

end
end Barrier.Rig

