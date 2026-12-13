import Triad.LetterSlots

/-! Exact counts on all the letter intervals, with a distinguished
anchor chosen in the unused final interval. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {α : Type} {a : List α} {x o : α} {n i j g S L A T D t M : ℕ}

theorem filtered (p : α → Bool) (h : a.Nodup) (v : j≤a.length)
    (q : ∀ x∈a, p x=true ↔ i≤a.idxOf x ∧ a.idxOf x<j) :
    (a.filter p).length=j-i := by
  rw [←List.toFinset_card_of_nodup (h.filter _),←Nat.card_Ico]
  refine card_bij (fun x _ => a.idxOf x) ?_ ?_ ?_
  · intro x t
    obtain ⟨e,m⟩ := List.mem_filter.mp (List.mem_toFinset.mp t)
    exact mem_Ico.mpr ((q x e).mp m)
  · intro x u y w e
    have s := List.idxOf_lt_length_iff.mpr (List.mem_filter.mp (List.mem_toFinset.mp u)).1
    have t := List.idxOf_lt_length_iff.mpr (List.mem_filter.mp (List.mem_toFinset.mp w)).1
    exact (List.getElem_idxOf s).symm.trans
      ((getElem_congr rfl e s).trans (List.getElem_idxOf t))
  intro k l
  have m := mem_Ico.mp l
  have t := m.2.trans_le v
  have z := List.getElem_mem t
  exact ⟨a[k],List.mem_toFinset.mpr (List.mem_filter.mpr ⟨z,(q _ z).mpr
    (by rw [h.idxOf_getElem k t];exact m)⟩),h.idxOf_getElem k t⟩

theorem assigned_count (d : a.Nodup) (v : spent a.length L T<a.length) (h : i<T) :
    (a.filter (holds a L T i)).length=amount a.length L i := by
  have e := (spent_mono a.length L h).trans v.le
  have y : spent a.length L (i+1)-spent a.length L i=amount a.length L i := by
    rw [spent_succ,Nat.add_sub_cancel_left]
  rw [←y]
  exact filtered _ d e (fun _ _ => holds_iff.trans (and_iff_right h))

theorem fixed_count (d : a.Nodup) (L T : ℕ) :
    (a.filter (fixedLetter a L T)).length=a.length-spent a.length L T :=
  filtered _ d le_rfl (fun _ t => fixed_iff.trans (and_iff_left (List.idxOf_lt_length_iff.mpr t)).symm)

theorem has_anchor (h : a.Nodup) (v : spent a.length L T<a.length) :
    ∃ o∈a, fixedLetter a L T o=true := by
  refine ⟨a[spent a.length L T],List.getElem_mem v,fixed_iff.mpr ?_⟩
  rw [h.idxOf_getElem _ v]

theorem stock_count (d : a.Nodup) (v : spent a.length L T<a.length) (h : i<T)
    (p : 0<amount a.length L i) (o : α) :
    ∃ b, Census (trackFleet o v) a i (a.length-spent a.length L T) (amount a.length L i) b := by
  refine ⟨_,d,fixed_count d L T,assigned_count d v h,rfl,?_⟩
  change Fintype.card (Fin (max 1 (amount a.length L i)))=_
  rw [Fintype.card_fin,max_eq_right p]

end
end Barrier.Lift.Growth

