import Triad.ReadCut

/-! Two cuts coincide only at an identified position in one
journey or at the shared endpoint of successive journeys. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad
open scoped Classical

namespace Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

theorem parts (l : i<J.size) :
    i<J.n+1 ∨ ∃ q, q<length c.k ∧ i=J.n+1+q := by
  unfold size at l
  by_cases e : i<J.n+1
  · exact .inl e
  exact .inr ⟨i-(J.n+1),by omega,by omega⟩

theorem positive (r : c.K=K c.H) (l : i<J.size) (m : j<Q.size)
    (e : J.cut (i+1)=Q.cut (j+1)) (b : J.board (i+1)=Q.board (j+1)) : i=j ∧ J.start=Q.start := by
  rcases parts l with w|⟨p,w,rfl⟩ <;> rcases parts m with d|⟨q,d,rfl⟩
  · exact same_tree r w d e b
  · rw [Nat.add_assoc (Q.n+1),Q.final_jobs] at e
    exact (mixed r w _ _ e).elim
  · rw [Nat.add_assoc (J.n+1),J.final_jobs] at e
    exact (mixed r d _ _ e.symm).elim
  rw [Nat.add_assoc (J.n+1),J.final_jobs,Nat.add_assoc (Q.n+1),Q.final_jobs] at e
  rw [Nat.add_assoc (J.n+1),J.tail_at,Nat.add_assoc (Q.n+1),Q.tail_at] at b
  obtain ⟨x,h⟩ := same_extra r w d e b
  exact ⟨by rw [(equal h).1,x],h⟩

theorem zero (r : c.K=K c.H) (l : i<J.size) (e : J.cut (i+1)=Q.cut 0) : i+1=J.size := by
  rw [Q.before (by omega)] at e
  rcases parts l with w|⟨p,w,rfl⟩
  · rw [J.next r w] at e
    exact (root_ne (J.tree.tree.1.legal _ w) Q.tree.tree.1.root.1 Q.tree.tree.1.root.2
      Q.tree.tree.1.child (congrArg Badge.place e)).elim
  rw [Nat.add_assoc (J.n+1),J.final_jobs] at e
  have v : kind c.k (p+1)=(Q.f 0).fromKind := congrArg (fun x => x.place.kind) e
  unfold size
  simp [fromKind,Q.tree.tree.1.root.2] at v
  by_contra ne
  simp [kind,show p+1≠length c.k by omega] at v

theorem both_zero (r : c.K=K c.H) (e : J.cut 0=Q.cut 0) (b : J.board 0=Q.board 0) :
    J.start=Q.start := by
  have x : J.start.B=Q.start.B := (J.top (Nat.zero_le _) r).1.symm.trans
    ((congrArg Badge.B e).trans (Q.top (Nat.zero_le _) r).1)
  have y : J.start.clock=Q.start.clock := (J.top (Nat.zero_le _) r).2.1.symm.trans
    ((congrArg Badge.clock e).trans (Q.top (Nat.zero_le _) r).2.1)
  have t : J.start.time=Q.start.time := by
    have v := (J.top (Nat.zero_le _) r).2.2.1.symm.trans
      ((congrArg Badge.time e).trans (Q.top (Nat.zero_le _) r).2.2.1)
    have := J.tree.clock
    have := Q.tree.clock
    omega
  have q : (J.v 0).R=(Q.v 0).R := by
    rw [←J.file (Nat.zero_le _) r,←Q.file (Nat.zero_le _) r,e]
  rw [J.tree.start,Q.tree.start] at q
  change J.start.R=Q.start.R at q
  rw [J.begin_at,Q.begin_at] at b
  generalize J.start=h,Q.start=w at b x y t q ⊢
  cases h;cases w;congr

theorem identify (r : c.K=K c.H) (l : i≤J.size) (m : j≤Q.size)
    (e : J.cut i=Q.cut j) (b : J.board i=Q.board j) :
    (i=j ∧ J.start=Q.start) ∨ (i=0 ∧ j=Q.size) ∨ (i=J.size ∧ j=0) := by
  cases i <;> cases j
  · exact .inl ⟨rfl,both_zero r e b⟩
  · exact .inr (.inl ⟨rfl,zero r m e.symm⟩)
  · exact .inr (.inr ⟨zero r l e,rfl⟩)
  obtain ⟨a,b⟩ := positive r l m e b
  exact .inl ⟨congrArg Nat.succ a,b⟩

end Journey
end
end Barrier.Rig

