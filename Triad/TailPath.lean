import Triad.TailRows

/-! Existence, reversibility and injectivity for the entire final stretch,
including its joins to the initial and final virtual tree files. -/
namespace Barrier.Tail.Setup
noncomputable section
open Timeline Timeline.Job Marker Ledger Triad
variable {α U D : Type*} {s t : ℕ} {P : Kit α U D s t} {c : Config}
  (a : Setup P c)

inductive Path (x : Frame P) : ℕ → Frame P → Prop
  | start : Path x 0 x
  | step {i : ℕ} {j : Site s t} {y v : Frame P} :
    Path x i y → a.Step i j y v → Path x (i+1) v

variable {a} {i n : ℕ} {x y v z : Frame P} {b : Box}

theorem Path.forward (p : a.Path x n y) (q : a.Path x n z) : y=z := by
  induction p generalizing z with
  | start => cases q; rfl
  | step p r ih =>
    cases q with
    | step q d =>
      cases ih q
      exact (r.unique d).2

theorem Path.reverse (p : a.Path x n y) (q : a.Path v n y) : x=v := by
  induction p with
  | start => cases q; rfl
  | step p r ih =>
    cases q with
    | step q d =>
      cases (r.inverse d).2
      exact ih q

theorem Path.unchanged (p : a.Path x n y) (ne : ∀ i, i < n → b≠c.box i) :
    P.grade x.raw b=P.grade y.raw b := by
  induction p with
  | start => rfl
  | step p r ih =>
    exact (ih (fun i l => ne _ (by omega))).trans (r.turn.plain.elsewhere (ne _ (by omega))).1

theorem Path.margin (p : a.Path x n y) (b : Box) :
    P.grade y.raw b≤P.grade x.raw b+1 ∧ P.grade x.raw b≤P.grade y.raw b+1 := by
  induction p with
  | start => omega
  | @step i j v z h r ih =>
    by_cases eq : b=c.box i
    · subst b
      rw [h.unchanged (fun k l => c.distinct (by omega))]
      exact ⟨r.turn.plain.change.1,r.turn.plain.change.2.1⟩
    rw [← (r.turn.plain.elsewhere eq).1]
    exact ih

theorem Path.data (p : a.Path x n y) :
    y.B=x.B ∧ y.R=x.R ∧ y.time=x.time ∧ y.clock=boundary c.A n x.clock ∧
      y.raw.val.light=x.raw.val.light ∧ P.mass y.raw c.root=P.mass x.raw c.root := by
  induction p with
  | start => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | step p r ih =>
    obtain ⟨h,e,t,d,l,m⟩ := ih
    exact ⟨r.hidden.trans h,r.file.trans e,r.time.trans t,
      by rw [r.clock,d,forward_step],r.turn.plain.unlit.trans l,
      (r.turn.plain.elsewhere (c.other _)).2.symm.trans m⟩

theorem Path.physical (p : a.Path x n y) {sx : Store}
    (h : ClosedPage c.H x.time x.R (P.mass x.raw c.root) sx) :
    lawful c n y (retire sx x.time (P.mass x.raw c.root) n) := by
  obtain ⟨_,u,t,_,_,e⟩ := p.data
  unfold lawful
  rw [u,t,e]
  exact h.correct n

theorem run (a : Setup P c) (x : Frame P) (hi : n≤length c.k)
    (cap : ∀ i, i < n → 1≤P.grade x.raw (c.box i)) : ∃! y, a.Path x n y := by
  suffices ∃ y, a.Path x n y by
    obtain ⟨y,h⟩ := this
    exact ⟨y,h,fun _ q => q.forward h⟩
  induction n with
  | zero => exact ⟨x,.start⟩
  | succ n ih =>
    obtain ⟨v,p⟩ := ih (by omega) (fun i l => cap _ (by omega))
    obtain ⟨y,j,u⟩ := a.outgoing (show n<length c.k by omega) v
      (by rw [← p.unchanged (fun i l => c.distinct (by omega))]; exact cap n (by omega))
    exact ⟨_,.step p u⟩

theorem recover (a : Setup P c) (y : Frame P) (hi : n≤length c.k)
    (cap : ∀ i, i < n → 1≤P.grade y.raw (c.box i)) : ∃! x, a.Path x n y := by
  suffices ∃ x, a.Path x n y by
    obtain ⟨x,h⟩ := this
    exact ⟨x,h,fun _ q => q.reverse h⟩
  induction n generalizing y with
  | zero => exact ⟨y,.start⟩
  | succ n ih =>
    obtain ⟨v,j,u⟩ := a.incoming (show n<length c.k by omega) y (cap _ (by omega))
    obtain ⟨x,p⟩ := ih v (by omega) (fun i l => by
      rw [(u.turn.plain.elsewhere (c.distinct l.ne)).1]
      exact cap i (by omega))
    exact ⟨_,.step p u⟩

theorem Path.final (p : a.Path x (length c.k) y)
    {sx : Store} (h : ClosedPage c.H x.time x.R (P.mass x.raw c.root) sx)
    (lt : x.clock<c.A^c.k) :
    y.clock=(x.clock+1)%(c.A^c.k) ∧ lawful c (length c.k) y (empty y.R) := by
  have e := p.data
  have ok := p.physical h
  rw [h.clean (by unfold length; omega),← e.2.1] at ok
  exact ⟨e.2.2.2.1.trans (complete c.pos _ lt),ok⟩

end
end Barrier.Tail.Setup

