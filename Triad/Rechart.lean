import Triad.SpellFamily

/-! Replace the completed rows of one full pre-row by a cyclic chart.
Each new row has full visibility, so changing its cut preserves coverage. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Partition
variable {α : Type} {r : Row α} {p x : List α} {z : α} {h : ℕ}

theorem based_chart (hr : r.Valid) (hz : z∉r.base) (ne : z≠r.satellite) :
    BasedOn (z::r.base) r.satellite (fullChart r.base z r.satellite) := by
  intro s e
  have q := fullChart_valid hr.1 hz hr.2.1 ne.symm _ e
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
  refine ⟨q,?_,rfl,Or.inl (fullChartAt_length _ _ _ _).symm⟩
  apply (List.perm_append_comm (l₁:=rot r.base j) (l₂:=[z])).trans
  exact (rot_perm _ _).cons z

theorem chart_cover (hr : r.Valid) (hf : r.visible=r.base.length)
    (hz : z∉r.base) (ne : z≠r.satellite) (out : Shows (fullChart r.base z r.satellite) x) :
    Shows (Completion.completeRows r z) x := by
  intro t e p u
  have v := (Completion.completeRows_valid hr hz ne t e).1
  rw [Completion.completeRows_eq_fullRows z hf] at e
  have sat : t.satellite=r.satellite := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp e; rfl
  have ins := (Transport.fullRows_cyclicEq_iff_inInsertionBlock r z t.base).mp
    ⟨_,e,CyclicEq.refl (by have := v.2.2; intro a;rw [a] at this;simp at this;omega)⟩
  obtain ⟨w,m,cyc⟩ := (fullChart_cyclicEq_iff_inInsertionBlock _ _ _ r.satellite).mpr ins
  have data := based_chart hr hz ne _ m
  have f : w.visible=w.base.length := (fullChart_visible _ _ _ _ m).trans
    (fullChart_base_length _ _ _ _ m).symm
  apply out _ m p
  rw [Row.assigned_iff_inInsertionBlock_of_full data.1 f,data.2.2.1,
    InInsertionBlock.congr_base cyc,← sat]
  exact u.inInsertionBlock v

theorem chart_fee (r : Row α) (z : α) (len : r.base.length=h+1) :
    fee h (fullChart r.base z r.satellite) = Cost.price h := by
  unfold fee
  have l (w : Rows α) (v : ∀ u∈w, u.visible=r.base.length+1) :
      (w.map Row.visible).sum=(r.base.length+1)*w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,v _ List.mem_cons_self,
        ih (fun u m => v u (List.mem_cons_of_mem _ m)),Nat.add_comm]
  rw [l _ (fullChart_visible _ _ _),fullChart_length,len]
  unfold Cost.price
  ring

theorem chart_word (hr : r.Valid) (hf : r.visible=r.base.length)
    (hz : z∉r.base) (ne : z≠r.satellite) (len : r.base.length=h+1) (l : 1≤h) :
    ∃ x, Shows (Completion.completeRows r z) x ∧ x.length=Cost.price h+h ∧
      (r.base.take h).IsPrefix x ∧ (r.base.take h).IsSuffix x := by
  have non : 1≤r.base.length := by omega
  have start : (fullChartAt r.base z r.satellite 0).head=r.base.take h := by
    rw [fullChartAt_head _ _ _ _ non,len]
    simp
  have ok : sizes h (fullChart r.base z r.satellite) := by
    intro q e
    rw [fullChart_visible _ _ _ q e,fullChart_base_length _ _ _ q e,len]
    omega
  have c := fullChart_closedTrail r.base z r.satellite non
  have d := chart_fee r z len
  generalize eq : fullChart r.base z r.satellite=ts at ok c d
  cases ts with
  | nil => exact (c.1 rfl).elim
  | cons a ts =>
    have first : a=fullChartAt r.base z r.satellite 0 := by
      have g : (fullChart r.base z r.satellite)[0]'(by rw [fullChart_length];exact non)=a := by simp [eq]
      simpa [fullChart] using g.symm
    obtain ⟨y,w,e,v,k⟩ := spell_loop c ok l
    rw [first,start] at v k
    rw [d] at e
    rw [← eq] at w
    exact ⟨_,chart_cover hr hf hz ne w,e,v,k⟩

end Barrier.Assemble

