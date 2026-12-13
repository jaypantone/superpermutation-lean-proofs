import Triad.JourneyCut

/-! The raw data and the full display recover the origin and
position at every positive cut. The start is distinguished from
all interior cuts. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad
open scoped Classical

namespace Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

theorem same_tree (r : c.K=K c.H) (u : i<J.n+1) (w : j<Q.n+1)
    (e : J.cut (i+1)=Q.cut (j+1)) (b : J.board (i+1)=Q.board (j+1)) :
    i=j ∧ J.start=Q.start := by
  have t := J.top u r
  have t' := Q.top w r
  have bh := t.1.symm.trans ((congrArg Badge.B e).trans t'.1)
  have cl := t.2.1.symm.trans ((congrArg Badge.clock e).trans t'.2.1)
  have tm : (J.start.time+(i+1))%64=(Q.start.time+(j+1))%64 :=
    t.2.2.1.symm.trans ((congrArg Badge.time e).trans t'.2.2.1)
  have file : (J.v (i+1)).R=(Q.v (j+1)).R := by rw [←J.file u r,←Q.file w r,e]
  rw [J.tree_at u,Q.tree_at w] at b
  have cut : J.v (i+1)=Q.v (j+1) := by
    generalize J.v (i+1)=x,Q.v (j+1)=y at b file ⊢
    cases x;cases y;congr
  rw [J.next r u,Q.next r w] at e
  have place : (J.f i).target=(Q.f j).target := congrArg Badge.place e
  have jt := J.earlier u
  rw [bh] at jt
  obtain ⟨h,d,s,_⟩ := jt.reconstruct (Q.earlier w) (covers K c) J.tree.clock Q.tree.clock tm place cut
  rw [J.tree.start,Q.tree.start] at s
  have raw : J.start.raw=Q.start.raw := congrArg Virtual.raw s
  have log : J.start.R=Q.start.R := congrArg Virtual.R s
  refine ⟨h,?_⟩
  generalize J.start=x,Q.start=y at raw log bh cl d ⊢
  cases x; cases y; congr

theorem same_extra (r : c.K=K c.H) (u : i< length c.k) (w : j< length c.k)
    (e : J.extra (i+1)=Q.extra (j+1)) (b : (J.endgame (i+1)).raw=(Q.endgame (j+1)).raw) :
    i=j ∧ J.start=Q.start := by
  have t : kind c.k (i+1)=kind c.k (j+1) := congrArg (fun x => x.place.kind) e
  have h := target_inj t
  subst j
  have file : (J.endgame (i+1)).R=(Q.endgame (i+1)).R :=
    (J.end_file u r).symm.trans (by rw [e,Q.end_file u r])
  have bh : (J.endgame (i+1)).B=(Q.endgame (i+1)).B := congrArg Badge.B e
  have clk : (J.endgame (i+1)).clock=(Q.endgame (i+1)).clock := congrArg Badge.clock e
  have tm : ((J.endgame (i+1)).time+(i+1))%64=((Q.endgame (i+1)).time+(i+1))%64 :=
    congrArg Badge.time e
  have lj : (J.endgame (i+1)).time<64 := by rw [(J.run u).data.2.2.1];exact Nat.mod_lt _ (by decide)
  have lq : (Q.endgame (i+1)).time<64 := by rw [(Q.run w).data.2.2.1];exact Nat.mod_lt _ (by decide)
  have tz : (J.endgame (i+1)).time=(Q.endgame (i+1)).time := by omega
  have z : J.endgame (i+1)=Q.endgame (i+1) := by
    generalize J.endgame (i+1)=x,Q.endgame (i+1)=y at b file bh clk tz ⊢
    cases x; cases y;congr
  have path := J.run u
  rw [z] at path
  exact ⟨rfl,(J.tree.restore Q.tree (path.reverse (Q.run w))).1⟩

theorem mixed (r : c.K=K c.H) (l : i<J.n+1) (Q : Journey R K c a) (j : ℕ) :
    J.cut (i+1)≠Q.extra (j+1) := by
  rw [J.next r l]
  intro e
  exact (target_split (c:=c) (i:=j) (x:=(Q.endgame (j+1)).clock)
    (l:=c.signal (Q.endgame (j+1)).raw.val.light) (J.tree.tree.1.legal _ l))
      (congrArg Badge.form e)

end Journey
end
end Barrier.Rig

