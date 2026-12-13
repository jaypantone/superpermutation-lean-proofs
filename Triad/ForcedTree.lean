import Triad.OnlineTree

/-! Agreement of two arbitrary online trees until the shorter one ends.
In particular no successful prefix can be stranded at a non-root cut. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker
variable {α U : Type*} {s t : ℕ} {R : Rig α U s t}
  {K : Arity} {H n m i q time : ℕ} {B : Latent} {f g : Log}
  {v z : ℕ → Virtual R.State Entry} {p r : Job} {w : Ticket}
  {x y : R.State} {top : Box → Prop}

theorem bare_next (a : Script K H n f) (b : Script K H m g) (l : i<n) (h : i<m)
    (past : Same f g i) : (f i).bare=(g i).bare := by
  cases i with
  | zero => exact a.initial b l h
  | succ i => exact a.successor b l h (past i (by omega))

theorem settled_bound {score : Box → ℕ} (e : p.bare=r.bare)
    (a : Legal K H p) (u : Settled score p) (v : Settled score r) : r.b ≤ p.b := by
  by_contra! b
  have start : p.g=r.g := by have h := congrArg Job.g e; exact h
  have cells : p.box=r.box := by have h := congrArg Job.box e; exact h
  have h := u.1
  rw [cells] at h
  exact (v.2 p.b (start ▸ a.last) b).not_ge h

theorem same_settled {score : Box → ℕ} (e : p.bare=r.bare)
    (a : Legal K H p) (b : Legal K H r) (u : Settled score p) (v : Settled score r) :
    p=r :=
  Job.full e (le_antisymm (settled_bound e.symm b v u) (settled_bound e a u v))

theorem ordered_step (a : Script K H n f) (b : Script K H m g)
    (p : R.Ordered K H time B f v n) (r : R.Ordered K H time B g z m)
    (l : i<n) (h : i<m) (past : Same f g i) (old : ∀ j, j≤ i → v j=z j) :
    v (i+1)=z (i+1) ∧ f i=g i := by
  obtain ⟨sv,pv,bv⟩ := p i l
  obtain ⟨sz,pz,bz⟩ := r i h
  have e := bare_next a b l h past
  rw [← R.bare_move H e,← R.issue_eq K H time B past e old,← old i le_rfl] at pz
  have unique := ((R.rig K f time B).laws _ _).good a.toWalk l
  have raw := unique.single_output ((R.eq_move K H time B f i _ _ _).mpr pv)
    ((R.eq_move K H time B f i _ _ _).mpr pz)
  rw [← R.bare_update K H time i e,← old i le_rfl] at sz
  have files := sv.trans sz.symm
  have states : v (i+1)=z (i+1) := by
    generalize v (i+1)=u, z (i+1)=w at raw files ⊢
    cases u; cases w; congr
  rw [states] at bv
  exact ⟨states,same_settled e (a.legal _ l) (b.legal _ h) bv bz⟩

theorem history.forward (a : R.history K H top time B n f v)
    (b : R.history K H top time B m g z) (start : v 0=z 0)
    (ln : i≤n) (lm : i≤m) : Same f g i ∧ ∀ j, j≤ i → v j=z j := by
  induction i with
  | zero => exact ⟨fun _ l => by omega,fun j l => by rw [show j=0 by omega,start]⟩
  | succ i ih =>
    obtain ⟨past,old⟩ := ih (by omega) (by omega)
    obtain ⟨d,e⟩ := ordered_step a.1 b.1 (ordered_of a.2.2) (ordered_of b.2.2) ln lm past old
    constructor
    · intro j l
      by_cases eq : j=i
      · rw [eq,e]
      exact past _ (by omega)
    intro j l
    by_cases eq : j=i+1
    · rw [eq,d]
    exact old _ (by omega)

theorem terminal_end (a : Script K H n f) (l : i<n) (last : Final K H (f i)) : i+1=n := by
  by_contra! u
  obtain ⟨_,r,_⟩ := guide_real (a.next i (by omega)) (a.legal _ (by omega))
  have j := a.legal _ l
  have h := j.high
  have := j.first
  have := j.last
  have := last.root
  rw [show (f i).b=H by omega,last.terminal j] at r
  contradiction

theorem history.longest (a : R.history K H top time B (n+1) f v)
    (b : R.history K H top time B m g z) (last : Final K H (f n)) (start : v 0=z 0) :
    m≤n+1 := by
  by_contra! u
  have e := (a.forward b start le_rfl u.le).1 n (by omega)
  rw [e] at last
  exact u.ne (terminal_end b.1 (by omega) last)

theorem history.extend (a : R.history K H top time B n f v) (tree : Tree K H)
    (cover : contains K H top) :
    ∃ m g z, R.history K H top time B (m+1) g z ∧ Final K H (g m) ∧
      n≤m+1 ∧ Same f g n ∧ ∀ j, j≤n → v j=z j := by
  obtain ⟨m,g,z,last,e,b⟩ := run (x:=v 0) tree time B a.2.1 cover
  have l := b.longest a last e
  exact ⟨m,g,z,b,last,l,a.forward b e.symm le_rfl l⟩

end
end Barrier.Rig

