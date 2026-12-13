import Triad.Guard

/-! The two uses of threshold replacement. Inside a permitted interval
the count tests force equal predictions. At a ready match the predictions
can be read directly on the output. -/
namespace Barrier
variable {g h H r t : ℕ} {x y z : Grades}

theorem Arrival.false_before (a : Arrival y x g h H) (e : Edit y z t)
    {i : ℕ} (gi : g ≤ i) (ih : i < h) : z i ≤ 1 := by
  have v := (e.close i).2
  rw [← a.same i (by omega),a.failed _ gi ih] at v
  omega

theorem Arrival.pred_eq (a : Arrival y x g h H) (hr : Weak r)
    (eq : ∀ i, g ≤ i → i ≤ H → (r ≤ x i ↔ r ≤ z i))
    (past : ∀ i, h < i → i ≤ H → x i = z i) (bit : Prop) :
    forecast x g H r bit = forecast z g H r bit := by
  have gh := Nat.le_trans a.start a.stop
  have u := hit_congr gh eq
  unfold forecast
  rw [← u]
  apply seek_congr gh
  intro i gi hi
  split
  · exact Iff.rfl
  · next n =>
      by_cases ih : h < i
      · rw [past i ih hi]
      have e := eq i gi hi
      have w := hr.2
      have lt : ¬r ≤ x i := by
        intro ok
        have f : hit x g H r ≤ i := seek_le gi (Or.inl ok)
        have l := a.pre_hit hr
        omega
      omega

theorem Arrival.ready_input (a : Arrival y x g h H) (ready : 6 ≤ y h) (hr : Weak r) :
    (∀ i, (r ≤ x i ↔ r ≤ y i)) ∧
    ∀ bit, forecast x g H r bit = forecast y g H r bit := by
  have c : ∀ i, (r ≤ x i ↔ r ≤ y i) := by
    intro i
    by_cases u : i = h
    · subst i
      have := hr.2
      have := a.down
      omega
    rw [a.same i u]
  exact ⟨c,a.pred_eq hr (fun i _ _ => c i) (fun i ih _ => a.same i (by omega))⟩

/-- When the proposed change is outside the permitted interval, the two
mass checks use a common interval containing the true change but not the
proposed one. The interval endpoint is a weak threshold hit. -/
theorem Arrival.outside (a : Arrival y x g h H) (e : Edit y z t)
    (ht : t < g ∨ barrier y g H < t) :
    ∃ r, Weak r ∧ hit x g H r = hit z g H r ∧
      h ≤ hit x g H r ∧ hit x g H r ≤ barrier y g H := by
  obtain ⟨r,hr,eq,_⟩ := common_weak a.toEdit a.toEdit
  obtain ⟨hb,bH,by'⟩ := a.bounds
  have gh := Nat.le_trans a.start a.stop
  have yx : 6 ≤ y (barrier y g H) := by'
  have hx := (a.close (barrier y g H)).1
  have hz := (e.close (barrier y g H)).1
  have gr := hr.2
  have gb := Nat.le_trans a.start hb
  have ub : hit x g H r ≤ barrier y g H :=
    seek_le gb (Or.inl (show r ≤ x (barrier y g H) by omega))
  have vb : hit z g H r ≤ barrier y g H :=
    seek_le gb (Or.inl (show r ≤ z (barrier y g H) by omega))
  have c : ∀ i, g ≤ i → i ≤ barrier y g H → (r ≤ x i ↔ r ≤ z i) := by
    intro i gi ib
    rw [e.same i (by omega)]
    by_cases j : i = h
    · rwa [j]
    rw [a.same i j]
  refine ⟨r,hr,?_,a.pre_hit hr,ub⟩
  obtain ⟨xf,xt⟩ : g ≤ hit x g H r ∧ (r ≤ x (hit x g H r) ∨ H ≤ hit x g H r) :=
    seek_spec _ _ _
  obtain ⟨zf,zt⟩ : g ≤ hit z g H r ∧ (r ≤ z (hit z g H r) ∨ H ≤ hit z g H r) :=
    seek_spec _ _ _
  exact le_antisymm
    (seek_le zf (zt.imp_left (c _ zf vb).mpr))
    (seek_le xf (xt.imp_left (c _ xf ub).mp))

theorem Arrival.inside_off (a : Arrival y x g h H) (e : Edit y z t) (th : t ≤ h)
    (hr : Weak r) {i : ℕ} (gi : g ≤ i) (ne : i ≠ h) : r ≤ x i ↔ r ≤ z i := by
  by_cases ih : i < h
  · have := a.false_before e gi ih
    have := a.failed i gi ih
    have := hr.1
    omega
  rw [a.same i ne,e.same i (by omega)]

end Barrier
