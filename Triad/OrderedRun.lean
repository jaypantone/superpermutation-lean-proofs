import Triad.Issue

/-! Local post-barriers are equivalent to the cut conditions in the
inverse theorem. The same turns leave the next top box untouched. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker
variable {α U : Type*} {s t : ℕ} {R : Rig α U s t}
  {K : Arity} {H n q b time : ℕ} {B : Latent} {f : Log}
  {v : ℕ → Virtual R.State Entry} {p : Job} {w : Ticket} {x y : R.State} {top : Box → Prop}

theorem change_box (a : R.move H p w x y) :
    ∃ h, p.g≤h ∧ h≤H ∧ R.static.edge p w h x y := by
  obtain ⟨h,l,m,d,_⟩ := a
  exact ⟨h,l,m,d⟩

theorem before_stop (a : R.move H p w x y) (l : Legal K H p)
    (stop : Settled (R.static.grade y) p) :
    ∃ h, p.g≤h ∧ h≤p.b ∧ R.static.edge p w h x y := by
  obtain ⟨h,lo,hi,d,no⟩ := a
  refine ⟨h,lo,?_,d⟩
  by_contra! lt
  have positive := (R.static.positive K H y p w p.b
    (Nat.le_trans (by decide : 1≤6) stop.1)).2
  exact no _ l.last lt (((R.static.laws K H).earlier p w h x y d _ l.last lt).mpr positive)

theorem Ordered.frozen (o : R.Ordered K H time B f v n) (a : Script K H n f)
    (l : q≤n) : Frozen (R.static.grade (v q).raw) q f := by
  induction q with
  | zero => exact fun i h => by omega
  | succ q ih =>
    intro i h
    have p := o _ l
    by_cases eq : i=q
    · rw [eq]; exact p.stop
    have iq : i<q := by omega
    obtain ⟨d,e⟩ := ih (by omega) _ iq
    obtain ⟨k,_,_,m⟩ := change_box p.turn
    have rot := R.static.acts K H m
    have same (t : ℕ) (lo : (f i).g≤t) (hi : t≤(f i).b) :
        R.static.grade (v q).raw ((f i).box t)=R.static.grade (v (q+1)).raw ((f i).box t) :=
      (rot.away _ (a.fresh iq l lo hi)).1
    refine ⟨(same _ (a.legal i (by omega)).last le_rfl) ▸ d,?_⟩
    intro t lo lt
    rw [← same _ lo lt.le]
    exact e _ lo lt

theorem Ordered.online (o : R.Ordered K H time B f v n) (a : Script K H n f) :
    (R.active K f time B H).Online H f time v n where
  cut _ l := o.frozen a l
  record i h := by rw [eq_update]; exact (o _ h).set
  fire i h := by
    rw [eq_issue _ _ (o _ h).set,eq_move]
    exact (o _ h).turn

theorem ordered_of (u : (R.active K f time B H).Online H f time v n) :
    R.Ordered K H time B f v n := by
  intro i l
  have e := u.record _ l
  rw [eq_update] at e
  have m := u.fire _ l
  rw [eq_issue _ _ e,eq_move] at m
  exact ⟨e,m,u.cut _ l i (by omega)⟩

theorem Ordered.new_top (o : R.Ordered K H time B f v n) (a : Script K H (n+1) f)
    (ready : R.cap top (v 0).raw 8) (cover : contains K H top) :
    8≤R.static.grade (v n).raw ((f n).box H) := by
  suffices ∀ i, i≤n → 8≤R.static.grade (v i).raw ((f n).box H) from this n le_rfl
  intro i l
  induction i with
  | zero => exact ready _ (cover _ ⟨_,a.proper (by omega),rfl⟩)
  | succ i ih =>
    have p := o _ l
    obtain ⟨k,lo,hi,m⟩ := before_stop p.turn (a.legal _ (by omega)) p.stop
    have ne := a.fresh (show i<n from l) (Nat.lt_succ_self n) lo hi (t:=H)
    exact (ih (by omega)).trans_eq ((R.static.acts K H m).away _ ne.symm).1

theorem ready_move (l : Legal K H p) (x : R.State) (w : Ticket)
    (h : 8≤R.static.grade x (p.box H)) :
    ∃ y, R.move H p w x y ∧ 7≤R.static.grade y (p.box H) := by
  let success := fun i => ∃ y, R.static.edge p w i x y
  have top : success H := (R.static.positive K H x p w H (by omega)).1
  have hi := Nat.le_trans l.last l.high
  let k := seek p.g H success
  obtain ⟨y,m⟩ := seek_hit hi top
  refine ⟨y,⟨k,(seek_spec _ _ _).1,seek_bound hi _,m,?_⟩,?_⟩
  · intro i lo lt d
    exact lt.not_ge (seek_le lo (Or.inl d))
  have rot := R.static.acts K H m
  by_cases eq : H=k
  · have e : R.static.grade x (p.box k) ≤ R.static.grade y (p.box k)+1 := rot.update.2.1
    rw [eq] at h ⊢
    omega
  have ne : p.box H≠p.box k := fun t => eq (congrArg Box.height t)
  exact Nat.le_trans (by omega : 7 ≤ R.static.grade x (p.box H)) (Nat.le_of_eq (rot.away _ ne).1)

end
end Barrier.Rig

