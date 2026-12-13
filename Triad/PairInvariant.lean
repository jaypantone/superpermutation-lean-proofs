import Triad.GapPair

/-! The entire residue and bit vector are invariant at an active
rotation. Equal test values allow at most two distinct deletions. -/
namespace Barrier.Gap
noncomputable section
open Finset
variable {α ι : Type*} [Fintype ι] {W U V T : ι → List α}
  {i j k : ι} {x y z : α} {Q : Rule α ι}

theorem Rule.invariant (a : Labels.Deletes W i x U) (b : Labels.Deletes W i y V)
    (nodup : (Q.order.flatMap W).Nodup) (atPair : Ends Q W U V i x y) :
    Q.value U x=Q.value V y := by
  have off (j : ι) (h : j ≠ i) : U j=V j := (a.off _ h).symm.trans (b.off _ h)
  obtain ⟨p,q,r,w,u,v⟩ := atPair
  have flags : Q.flags U=Q.flags V := by
    funext j
    by_cases e : j=i
    · subst j
      exact (Q.real _ _ p).trans (Q.real _ _ q).symm
    simp only [Rule.flags,off _ e]
  have live := congrArg Q.select flags
  have eq (f : (α → Hue) → Hue → List α → ℕ) : Q.sums U f=Q.sums V f := by
    funext c j
    by_cases e : j=i
    · subst j
      simp only [Rule.sums,p,q,ite_true]
    have h : Q.live U=Q.live V := live
    simp only [Rule.sums,h,off _ e]
  have diff : Q.lab.sum Q.digit U=Q.lab.sum Q.digit V := by
    have l := Labels.sum_diff (L:=Q.lab) (D:=Q.digit) off
    obtain ⟨_,_,h,d⟩ := Q.active_pair p
    obtain ⟨_,_,g,e⟩ := Q.active_pair q
    rw [h,g,Q.lab.pair d,Q.lab.pair e] at l
    omega
  have sign : Q.lab.sign x (Q.order.flatMap U)=Q.lab.sign y (Q.order.flatMap V) := by
    obtain ⟨s,t,ww,uu,vv⟩ := separate_list Q.once (Q.all i) a.off b.off
    rw [ww,w] at nodup
    have m : (s++[x,r]++y::t).Nodup := by simpa using nodup
    have hy : y∉s++[x,r] := fun h => (List.nodup_append.mp m).2.2 _ h _ List.mem_cons_self rfl
    have hx : x∉s := fun h =>
      (List.nodup_append.mp m.of_append_left).2.2 _ h _ List.mem_cons_self rfl
    rw [uu,vv,u,v]
    simpa [List.append_assoc] using (Q.lab.turn y x r s t hy hx).symm
  simp only [Rule.value,Labels.check,diff,sign,flags,eq]

omit [Fintype ι] in
theorem Ends.list (z : Ends Q W U V i x y) : ∃ r, W i=[x,r,y] := by
  obtain ⟨_,_,r,e,_⟩ := z
  exact ⟨r,e⟩

theorem Rule.at_most_two (a : Labels.Deletes W i x U) (b : Labels.Deletes W j y V)
    (c : Labels.Deletes W k z T) (nodup : (Q.order.flatMap W).Nodup)
    (eq : Q.value U x=Q.value V y) (other : Q.value U x=Q.value T z) :
    x=y ∨ x=z ∨ y=z := by
  obtain ⟨_,e⟩ := Rule.pair a b nodup eq
  obtain ⟨_,d⟩ := Rule.pair a c nodup other
  rcases e with ⟨rfl,_⟩|e|e
  · exact Or.inl rfl
  all_goals
    obtain ⟨_,h⟩ := e.list
    rcases d with ⟨rfl,_⟩|d|d
    · exact Or.inr (Or.inl rfl)
    all_goals
      obtain ⟨_,l⟩ := d.list
      have q := h.symm.trans l
      simp only [List.cons.injEq,and_true] at q
      first
      | exact Or.inr (Or.inl q.1)
      | exact Or.inr (Or.inr q.1)
      | exact Or.inl q.1.symm
      | exact Or.inr (Or.inr q.2.2)

end
end Barrier.Gap

