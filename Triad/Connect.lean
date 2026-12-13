import Triad.ReadTree
import Triad.Normalize

/-! Concatenating the dynamic tree and the final jobs. The top condition
uses precisely the union of legal tree top candidates and the final
boxes. Reversing a final segment does not damage the tree barriers. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
variable {α U : Type*} {s t : ℕ} (R : Rig α U s t)
  (K : Arity) (c : Config)

def topBoxes (z : Box) :=
  AllTop K c.H z ∨ ∃ i, i<length c.k ∧ z=c.box i

theorem covers : contains K c.H (topBoxes K c) := fun _ e => Or.inl e

abbrev StateAt := Frame R.static
def virtual (x : R.StateAt) : Virtual R.State Entry := ⟨x.raw,x.R⟩
def midway (x : R.StateAt) (n : ℕ) (y : Virtual R.State Entry) : R.StateAt :=
  ⟨y.raw,x.B,y.R,x.clock,(x.time+n)%64⟩

structure Whole (x : R.StateAt) (n : ℕ) (f : Log)
    (v : ℕ → Virtual R.State Entry) : Prop where
  clock : x.time < 64
  start : v 0=R.virtual x
  tree : R.history K c.H (topBoxes K c) x.time x.B (n+1) f v
  last : Final K c.H (f n)

variable {R K c} {n m q : ℕ} {x y : R.StateAt} {f g : Log}
  {v z : ℕ → Virtual R.State Entry}

theorem whole_exists (a : Tree K c.H) (cap : R.cap (topBoxes K c) x.raw 8)
    (t : x.time < 64) : ∃ n f v, R.Whole K c x n f v := by
  obtain ⟨n,f,v,l,h,e⟩ := run (x:=R.virtual x) a x.time x.B cap (covers K c)
  exact ⟨_,_,_,t,h,e,l⟩

namespace Whole
variable (a : R.Whole K c x n f v)
include a

theorem same (b : R.Whole K c x m g z) :
    n=m ∧ Same f g (n+1) ∧ ∀ i, i≤n+1 → v i=z i := by
  have e := a.start.trans b.start.symm
  have l := a.tree.longest b.tree a.last e
  have h := b.tree.longest a.tree b.last e.symm
  exact ⟨by omega,a.tree.forward b.tree e le_rfl h⟩

theorem endpoint (b : R.Whole K c x m g z) :
    R.midway x (n+1) (v (n+1))=R.midway x (m+1) (z (m+1)) := by
  obtain ⟨e,_,same⟩ := a.same b
  rw [same _ le_rfl,e]

theorem finish (kc : c.K=K c.H) :
    ClosedPage c.H ((x.time+(n+1))%64) (v (n+1)).R (R.static.mass (v (n+1)).raw c.root)
      ((R.active K f x.time x.B c.H).spool c.H f x.time v (n+1)) := by
  have z := (a.tree.trace (covers K c)).finish a.last rfl
  rw [c.at_root a.tree.1 (Nat.lt_succ_self _) a.last kc] at z
  exact normalized z (by omega)

theorem extras (i : ℕ) (h : i<length c.k) :
    8≤R.static.grade (v (n+1)).raw (c.box i) := by
  have u := a.tree.trace (covers K c)
  suffices ∀ j, j≤n+1 → 8≤R.static.grade (v j).raw (c.box i) from this _ le_rfl
  intro j l
  induction j with
  | zero => exact a.tree.2.1 _ (Or.inr ⟨_,h,rfl⟩)
  | succ j ih =>
    obtain ⟨k,_,_,m⟩ := u.change l
    exact (ih (by omega)).trans_eq (u.law.away _ _ _ _ _ m _
      (c.extra (a.tree.1.legal _ l) k i).symm).1

theorem location :
    (f n).target=⟨0,c.H,K c.H,fun _ => 0⟩ := by
  have eq : (f n).path c.H=fun _ => 0 := by
    funext i
    unfold Job.path
    split
    · next h => exact a.tree.1.normal _ (by omega) _ (Or.inr h)
    rfl
  have z := a.last.last
  rw [a.last.root] at z
  simp [Job.target,toKind,toLevel,toCount,a.last.step,a.last.root,z,eq]

theorem restore (b : R.Whole K c y m g z)
    (endpt : R.midway x (n+1) (v (n+1))=R.midway y (m+1) (z (m+1))) :
    x=y ∧ n=m ∧ Same f g (n+1) ∧ ∀ i, i≤n+1 → v i=z i := by
  have bt : x.B=y.B := by have e := congrArg Frame.B endpt; exact e
  have clk : x.clock=y.clock := by have e := congrArg Frame.clock endpt; exact e
  have time : (x.time+(n+1))%64=(y.time+(m+1))%64 := congrArg Frame.time endpt
  have raw : (v (n+1)).raw=(z (m+1)).raw := congrArg Frame.raw endpt
  have file : (v (n+1)).R=(z (m+1)).R := congrArg Frame.R endpt
  have eq : v (n+1)=z (m+1) := by
    generalize v (n+1)=v',z (m+1)=z' at raw file ⊢
    cases v'; cases z'; congr
  have r := b.tree
  rw [← bt] at r
  obtain ⟨l,t,h,same,prefixEq⟩ := a.tree.reconstruct r (covers K c)
    a.clock b.clock time (a.location.trans b.location.symm) eq
  rw [a.start,b.start] at h
  have r : x.raw=y.raw := congrArg Virtual.raw h
  have d : x.R=y.R := congrArg Virtual.R h
  refine ⟨?_,l,same,prefixEq⟩
  cases x; cases y; congr

end Whole
end
end Barrier.Rig

