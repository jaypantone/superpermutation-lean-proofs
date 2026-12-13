import Triad.Replay

/-! Two-sided inversion along an arbitrary fixed prefix of the schedule.
World contains the raw data, counter, edge values and latent vectors.
Index names the free 36-trit fields. A step adds its prediction at one
index before using the value there in the request. The two jobs that
seed a replay need only direct requests, without recursion.

The hypotheses on the raw move are for a *fixed* request. In particular
no inverse of the data-dependent sweep is an input hypothesis. -/
namespace Barrier
noncomputable section
universe u v w

inductive Query (C : Type w)
  | direct (c : C)
  | replay (log : Segment C) (n : ℕ)

namespace Query
variable {C : Type w}

def read : Query C → C
  | direct c => c
  | replay log n => log.decode n

inductive Same : Query C → Query C → Prop
  | direct (c : C) : Same (.direct c) (.direct c)
  | replay {P Q : Segment C} {n : ℕ} (eq : Segment.Same P Q n) :
      Same (.replay P n) (.replay Q n)

theorem Same.command {a b : Query C} (h : Same a b) : a.read = b.read := by
  cases h with
  | direct => rfl
  | replay eq => exact eq.independent

end Query

structure Virtual (World : Type u) (Index : Type v) where
  raw : World
  R : Index → Message

structure Program (World : Type u) (Index : Type v) (C : Type w) where
  key : ℕ → Index
  signal : ℕ → World → Message
  cut : ℕ → World → Prop
  move : ℕ → C → World → World → Prop
  before : ℕ → World → (Index → Message) → Query C
  after : ℕ → World → (Index → Message) → Query C

namespace Program
variable {W : Type u} {I : Type v} {C : Type w}
variable (P : Program W I C)
open scoped Classical

def record (q : ℕ) (x : Virtual W I) : I → Message :=
  Function.update x.R (P.key q) (x.R (P.key q) + P.signal q x.raw)

def recover (q : ℕ) (a : W) (R : I → Message) : Virtual W I :=
  ⟨a,Function.update R (P.key q) (R (P.key q) - P.signal q a)⟩

theorem record_recover (q : ℕ) (a : W) (R : I → Message) :
    P.record q (P.recover q a R) = R := by
  simp [record,recover]

theorem recover_record (q : ℕ) (x : Virtual W I) :
    P.recover q x.raw (P.record q x) = x := by
  simp [record,recover]

/-- A command is made on the pre-turn raw data with the new value Z in
the virtual file. Its old value is not available to the request. -/
def Step (q : ℕ) (x y : Virtual W I) : Prop :=
  P.cut q x.raw ∧ P.cut (q+1) y.raw ∧
  y.R = P.record q x ∧
  P.move q (P.before q x.raw (P.record q x)).read x.raw y.raw

/-- Local hypotheses before selecting a data-dependent command. -/
structure Local (q : ℕ) : Prop where
  next : ∀ c x y z, P.move q c x y → P.move q c x z → y = z
  prev : ∀ c x z y, P.move q c x y → P.move q c z y → x = z
  onto : ∀ c y, P.cut (q+1) y → ∃ x, P.cut q x ∧ P.move q c x y
  stable : ∀ c x y R, P.cut q x → P.cut (q+1) y → P.move q c x y →
    Query.Same (P.before q x R) (P.after q y R)

variable {P} {q : ℕ} {x y z : Virtual W I}

theorem Local.output (L : P.Local q) (a : P.Step q x y) (b : P.Step q x z) : y = z := by
  have e := L.next _ _ _ _ a.2.2.2 b.2.2.2
  have r := a.2.2.1.trans b.2.2.1.symm
  cases y; cases z; congr

theorem Local.inverse (L : P.Local q) (h : P.Step q x y) :
    P.move q (P.after q y.raw y.R).read x.raw y.raw := by
  obtain ⟨p,t,r,m⟩ := h
  have e := (L.stable _ _ _ y.R p t m).command
  rw [← e,r]
  exact m

theorem Local.input (L : P.Local q) (a : P.Step q x y) (b : P.Step q z y) : x = z := by
  have e := L.prev _ _ _ _ (L.inverse a) (L.inverse b)
  calc
    x = P.recover q x.raw y.R := by rw [a.2.2.1,P.recover_record]
    _ = P.recover q z.raw y.R := by rw [e]
    _ = z := by rw [b.2.2.1,P.recover_record]

theorem Local.reach (L : P.Local q) (ok : P.cut (q+1) y.raw) :
    ∃! x, P.Step q x y := by
  let c := (P.after q y.raw y.R).read
  obtain ⟨a,p,m⟩ := L.onto c y.raw ok
  have eq := (L.stable c a y.raw y.R p ok m).command
  have step : P.Step q (P.recover q a y.R) y := by
    refine ⟨p,ok,(P.record_recover q a _).symm,?_⟩
    rw [P.record_recover]
    exact eq.symm ▸ m
  exact ⟨_,step,fun _ other => L.input other step⟩

def Path (P : Program W I C) : ℕ → Virtual W I → Virtual W I → Prop
  | 0, x, y => P.cut 0 x.raw ∧ x = y
  | i+1, x, y => ∃ z, Path P i x z ∧ P.Step i z y

/-- Every admissible target at the cut has exactly one starting state.
Repeated uses of the same record index are allowed. -/
theorem backwards (P : Program W I C) (n : ℕ) (loc : ∀ i, i < n → P.Local i)
    (y : Virtual W I) (ok : P.cut n y.raw) : ∃! x, P.Path n x y := by
  induction n generalizing y with
  | zero => exact ⟨y,⟨ok,rfl⟩,fun _ h => h.2⟩
  | succ n ih =>
    obtain ⟨z,s,u⟩ := (loc n (by omega)).reach ok
    obtain ⟨x,h,k⟩ := ih (fun i hi => loc i (by omega)) z s.1
    refine ⟨x,⟨z,h,s⟩,?_⟩
    rintro w ⟨v,t,b⟩
    exact k w ((u _ b) ▸ t)

theorem forwards (P : Program W I C) (n : ℕ) (loc : ∀ i, i < n → P.Local i)
    (a : P.Path n x y) (b : P.Path n x z) : y = z := by
  induction n generalizing y z with
  | zero => exact a.2.symm.trans b.2
  | succ n ih =>
    obtain ⟨u,w,h⟩ := a
    obtain ⟨v,t,k⟩ := b
    have eq := ih (fun i hi => loc i (by omega)) w t
    subst v
    exact (loc n (by omega)).output h k

end Program
end
end Barrier
