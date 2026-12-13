import Triad.BoundaryKinds

/-! Concrete final turns. The request is computed on free data at
a cut, with no tree schedule, guesses, heights or physical copies
supplied as inputs. Time is the time at entry to the final stretch. -/
namespace Barrier.Tail
noncomputable section
open Timeline Timeline.Job Marker Ledger Triad

namespace Config
variable (c : Config)
def box (i : ℕ) : Box := ⟨c.H,fun _ => 0,c.H,4+i,0,0⟩
def root : Box := ⟨c.H,fun j => if j=c.H then c.K-1 else 0,c.H,3,c.K-1,0⟩

theorem other (i : ℕ) : c.root ≠ c.box i := by
  intro e
  have : 3=4+i := congrArg Box.kind e
  omega

theorem distinct {i j : ℕ} (ne : i≠j) : c.box i≠c.box j := by
  intro e
  have : 4+i=4+j := congrArg Box.kind e
  omega

theorem extra {p : Job} {K : Arity} (a : Legal K c.H p) (h i : ℕ) :
    p.box h ≠ c.box i := by
  intro e
  have : p.op=4+i := congrArg Box.kind e
  have := a.kind
  omega

theorem at_root {K : Arity} {n q : ℕ} {f : ℕ → Job}
    (a : Script K c.H n f) (r : q<n) (last : Final K c.H (f q)) (kc : c.K=K c.H) :
    (f q).box c.H=c.root := by
  have num : (f q).a=c.K-1 := by
    have := last.last
    rw [last.root,← kc] at this
    omega
  have path : (fun i => if c.H≤ i ∧ (f q).d≤ i then (f q).addr i else 0)=
      (fun i => if i=c.H then c.K-1 else 0) := by
    funext i
    by_cases eq : i=c.H
    · subst i
      have e : (f q).addr c.H=(f q).a := by rw [← last.root]; rfl
      simp [last.root,e,num]
    split
    · next e => rw [a.normal _ r _ (by omega)]
    rfl
  unfold Job.box root
  rw [path,last.root,last.step,num,ite_eq_right (by decide : ¬(3:ℕ)=2)]

end Config

variable {α U D : Type*} {s t : ℕ} (P : Kit α U D s t)

structure Frame where
  raw : P.State
  B : Latent
  R : File
  clock : ℕ
  time : ℕ

structure Setup (c : Config) where
  assign : ℕ → Label → U
  valid : ∀ i, i < length c.k → ∀ v, (P.tray (c.box i)).allowed (assign i v)

variable {P} {c : Config}

def info (c : Config) (i : ℕ) (x : Frame P) :=
  c.request x.time i x.R (P.mass x.raw c.root) x.B x.raw.val.light x.clock

def down (c : Config) (i : ℕ) (y : Frame P) : Frame P :=
  {y with clock := backward c.A i y.clock}

namespace Setup
variable (a : Setup P c)
def sectionAt (i : ℕ) (x : Frame P) := a.assign i (info c i x)

structure Step (i : ℕ) (j : Site s t) (x y : Frame P) : Prop where
  valid : i < length c.k
  turn : P.Turn (c.box i) (a.sectionAt i x) j x.raw y.raw
  hidden : y.B=x.B
  file : y.R=x.R
  clock : y.clock=forward c.A i x.clock
  time : y.time=x.time

variable {a} {i : ℕ} {j l : Site s t} {x y v : Frame P}

theorem Step.information (p : a.Step i j x y) : info c i x=info c i (down c i y) := by
  have m := (p.turn.plain.elsewhere (c.other i)).2
  simp only [info,down,p.hidden,p.file,p.time,p.clock,reverse c.pos,p.turn.plain.unlit,m]

theorem Step.unique (p : a.Step i j x y) (q : a.Step i l x v) : j=l ∧ y=v := by
  obtain ⟨eq,raw⟩ := p.turn.forward q.turn
  have b := p.hidden.trans q.hidden.symm
  have r := p.file.trans q.file.symm
  have d := p.clock.trans q.clock.symm
  have t := p.time.trans q.time.symm
  cases y; cases v; exact ⟨eq,by congr⟩

theorem Step.inverse (p : a.Step i j x y) (q : a.Step i l v y) : j=l ∧ x=v := by
  have eq : a.sectionAt i x=a.sectionAt i v :=
    congrArg (a.assign i) (p.information.trans q.information.symm)
  have w := p.turn
  rw [eq] at w
  obtain ⟨same,raw⟩ := w.reverse q.turn
  have b := p.hidden.symm.trans q.hidden
  have r := p.file.symm.trans q.file
  have d := congrArg (backward c.A i) (p.clock.symm.trans q.clock)
  rw [reverse c.pos,reverse c.pos] at d
  have t := p.time.symm.trans q.time
  cases x; cases v; exact ⟨same,by congr⟩

theorem outgoing (a : Setup P c) (li : i < length c.k) (x : Frame P)
    (h : 1≤P.grade x.raw (c.box i)) : ∃ y j, a.Step i j x y := by
  obtain ⟨z,j,u⟩ := (Kit.turn_exists (a.valid i li (info c i x)) h).1
  exact ⟨⟨z,x.B,x.R,forward c.A i x.clock,x.time⟩,j,li,u,rfl,rfl,rfl,rfl⟩

theorem incoming (a : Setup P c) (li : i < length c.k) (y : Frame P)
    (h : 1≤P.grade y.raw (c.box i)) : ∃ x j, a.Step i j x y := by
  obtain ⟨z,j,u⟩ := (Kit.turn_exists (a.valid i li (info c i (down c i y))) h).2
  let x := {down c i y with raw := z}
  refine ⟨x,j,li,?_,rfl,rfl,(prescribed c.pos _ _).symm,rfl⟩
  have eq : info c i x=info c i (down c i y) := by
    simp only [x,info,down, (u.plain.elsewhere (c.other i)).2,u.plain.unlit]
  unfold sectionAt
  rw [eq]
  exact u

end Setup
end
end Barrier.Tail

