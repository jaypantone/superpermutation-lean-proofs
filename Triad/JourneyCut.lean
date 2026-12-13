import Triad.Badge

/-! One raw board and one display at every cut of a journey.
Time is stored modulo 64 throughout. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad
open scoped Classical
namespace Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

variable (J : Journey R K c a)

def head (i : ℕ) := Badge.pre K (J.f i) (J.start.time+i) J.start.B J.start.clock
  (J.v i).raw.val.light (J.account i)
def afterCut (i : ℕ) := Badge.post K (J.f i) (J.start.time+(i+1)) J.start.B J.start.clock
  (J.v (i+1)).raw.val.light (J.account (i+1))
def extra (i : ℕ) := Badge.endAt c i (J.endgame i).time (J.endgame i).B
  (J.endgame i).clock (J.endgame i).raw.val.light (J.page i)
def cut (i : ℕ) := if i<J.n+1 then J.head i else J.extra (i-(J.n+1))

def initial (c : Config) (x : R.StateAt) :=
  Badge.root c x.time x.B x.clock x.raw.val.light x.R

theorem before (t : i<J.n+1) : J.cut i=J.head i := ite_eq_left t

theorem final_jobs (i : ℕ) : J.cut (J.n+1+i)=J.extra i := by
  rw [cut,ite_eq_right (show ¬J.n+1+i<J.n+1 by omega),Nat.add_sub_cancel_left]

theorem next (r : c.K=K c.H) (t : i<J.n+1) : J.cut (i+1)=J.afterCut i := by
  by_cases m : i+1<J.n+1
  · rw [J.before m,head,afterCut,Badge.transition J.tree.tree.1 m]
  have e : i=J.n := by omega
  subst i
  rw [cut,ite_eq_right (lt_irrefl _),Nat.sub_self,extra,J.joined,afterCut,
    Badge.last J.tree.last J.tree.location r]
  simp only [midway,Badge.endAt,Nat.add_zero,Nat.mod_mod]
  rfl

theorem first (T : Tree K c.H) : J.cut 0=initial c J.start := by
  have e : J.account 0=empty J.start.R := by
    rw [account,Device.spool,J.tree.start];rfl
  rw [J.before (by omega),head,e,←J.tree_at (Nat.zero_le _),J.begin_at,Nat.add_zero]
  exact Badge.first J.tree.tree.1 (by omega) (T.live _ T.positive le_rfl) _ _ _ _ _

theorem last (r : c.K=K c.H) : J.cut J.size=initial c J.finish := by
  have w := J.closed r
  have i := (J.run (le_refl (length c.k))).data
  have v : J.page (length c.k)=empty (J.endgame (length c.k)).R := by
    rw [i.2.1]
    exact w.clean (by unfold length;omega)
  rw [size,J.final_jobs,extra,v,Badge.final]
  simp only [initial,finish,display,Badge.root,Nat.mod_mod]

theorem lights (i : ℕ) : (J.cut i).light=(J.board i).val.light := by
  unfold cut
  split
  · next h => rw [J.tree_at h.le];rfl
  next h => rw [board,ite_eq_right h];rfl

theorem top (l : i≤J.n+1) (r : c.K=K c.H) :
    (J.cut i).B=J.start.B ∧ (J.cut i).clock=J.start.clock ∧
    (J.cut i).time=(J.start.time+i)%64 ∧ (J.cut i).log=J.account i := by
  cases i with
  | zero => rw [J.before (by omega)];exact ⟨rfl,rfl,rfl,rfl⟩
  | succ i =>
    rw [J.next r l];exact ⟨rfl,rfl,rfl,rfl⟩

theorem file (l : i≤J.n+1) (r : c.K=K c.H) :
    (J.cut i).log.view (J.cut i).time=(J.v i).R := by
  obtain ⟨_,_,t,h⟩ := J.top l r
  rw [t,h,Store.periodic _ (Nat.mod_mod _ 64)]
  exact (J.trace.physical l).2

theorem end_file (l : i≤length c.k) (r : c.K=K c.H) :
    (J.extra i).log.view (J.extra i).time=(J.endgame i).R := by
  unfold extra Badge.endAt
  simp only
  rw [Store.periodic _ (Nat.mod_mod _ 64)]
  exact (J.lawful r l).view

end Journey
end
end Barrier.Rig

