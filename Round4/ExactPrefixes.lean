import Round4.NativePrefixes

namespace Round4.RendererRanks
open Finset Round4.Catalogue CoefficientTwoPrecision
open StationaryCircle StationaryUpdate
open SuperpermutationUpperBound.Transport
variable {α : Type} [DecidableEq α] {M d r h : Nat} [NeZero M]

/-- All names after the mobile's actual insertion cut acquire the same
one-bit suffix. The comparison uses the stationary literal index. -/
theorem insertion_threshold (l : List α) (keep : α → Bool) (m z : α) (ne : m≠z) (hz : z∈l) (g : Nat) :
    erasedRank keep z (insertLetter l m g)=erasedRank keep z l+
      (if l.idxOf z<g then 0 else (keep m).toNat) := by
  let a := l.take g; let b := l.drop g
  have split : a++b=l := List.take_append_drop .. 
  change erasedRank keep z ((a++[m])++b)=_
  rw [List.append_assoc]
  by_cases early : l.idxOf z<g
  · have has := (List.mem_take_iff_idxOf_lt hz).mpr early
    have old := rank_left keep z a b has; rw [split] at old
    rw [rank_left _ _ _ _ has,ite_eq_left early,Nat.add_zero,old]
  · have no : z∉a := fun h => early ((List.mem_take_iff_idxOf_lt hz).mp h)
    have old := rank_right keep z a b no; rw [split] at old
    rw [rank_right _ _ _ _ no,rank_right _ _ _ _ (by simpa using Ne.symm ne),old,ite_eq_right early]
    cases eq : keep m <;> simp [eq]; omega

namespace Frame

private theorem endpoint_count (F : Frame α d M) (raw : RawGeometry r h F.shape) (keep : α → Bool) (x : Fin M) :
    erasedRank keep (F.bg x) (block F.bg F.res F.cuts x)=
      (univ.filter (fun i => F.cuts i=x ∧ keep (F.res i)=true)).card := by
  by_cases occupied : ∃ i, F.cuts i=x
  · obtain ⟨i,rfl⟩ := occupied
    rw [target_block _ _ _ (F.cuts_injective raw) i]
    have ne : F.res i≠F.bg (F.cuts i) := F.separate (some i) _
    simp only [erasedRank,List.idxOf_cons_ne _ ne,List.idxOf_cons_self,List.take_one]
    have eq (j) : F.cuts j=F.cuts i ↔ j=i := (F.cuts_injective raw).eq_iff
    simp only [eq]
    have filterEq : (univ.filter (fun j => j=i ∧ keep (F.res j)=true))=({i} : Finset _).filter (fun j => keep (F.res j)=true) := by ext j; simp
    rw [filterEq,Finset.filter_singleton]; cases yes : keep (F.res i) <;> simp [yes]
  · have none (i) : F.cuts i≠x := fun eq => occupied ⟨i,eq⟩
    simp [block,controlsAt_empty _ _ none,erasedRank,none]

/-- Exact count at a static guard. A kept stationary slot at the same
cut precedes the guard, so the slot inequality is closed at x. -/
theorem static_stationary (F : Frame α d M) (raw : RawGeometry r h F.shape) (keep : α → Bool) (x : Fin M) :
    erasedRank keep (F.bg x) F.stationary=
      (univ.filter (fun s => s.val<x.val ∧ keep (F.bg s)=true)).card+
      (univ.filter (fun i => (F.cuts i).val≤x.val ∧ keep (F.res i)=true)).card := by
  rw [F.stationary_erased keep x (F.bg x) ((mem_block ..).mpr (Or.inr rfl)),F.endpoint_count raw]
  let pre := univ.filter (fun i => (F.cuts i).val<x.val ∧ keep (F.res i)=true)
  let atX := univ.filter (fun i => F.cuts i=x ∧ keep (F.res i)=true)
  have dis : Disjoint pre atX := by
    apply disjoint_left.mpr; intro i hi h; have lt := (mem_filter.mp hi).2.1
    rw [(mem_filter.mp h).2.1] at lt; omega
  have split : (univ.filter (fun i => (F.cuts i).val≤x.val ∧ keep (F.res i)=true))=pre∪atX := by
    ext i; simp only [pre,atX,mem_union,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨le,ok⟩; rcases lt_or_eq_of_le le with lt|eq
      · exact Or.inl ⟨lt,ok⟩
      · exact Or.inr ⟨Fin.ext eq,ok⟩
    · rintro (⟨lt,ok⟩|⟨eq,ok⟩)
      · exact ⟨lt.le,ok⟩
      · exact ⟨eq ▸ le_rfl,ok⟩
  rw [split,card_union_of_disjoint dis]; exact Nat.add_assoc ..

/-- Exact count at the shared resident. Only earlier blocks can
contribute to its rank, including when its own cut is at the seam. -/
theorem resident_stationary (F : Frame α d M) (raw : RawGeometry r h F.shape) (keep : α → Bool) (j : Fin (d+2)) :
    erasedRank keep (F.res j) F.stationary=
      (univ.filter (fun s => s.val<(F.cuts j).val ∧ keep (F.bg s)=true)).card+
      (univ.filter (fun i => (F.cuts i).val<(F.cuts j).val ∧ keep (F.res i)=true)).card := by
  rw [F.stationary_erased keep (F.cuts j) (F.res j) ((mem_block ..).mpr (Or.inl ⟨j,rfl,rfl⟩)),
    target_block _ _ _ (F.cuts_injective raw) j]; simp [erasedRank]

end Frame
end Round4.RendererRanks

