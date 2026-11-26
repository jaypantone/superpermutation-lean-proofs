import Round4.ErasedRank

namespace Round4.RendererRanks.Frame
open Finset Round4.Catalogue CoefficientTwoPrecision
open StationaryCircle StationaryUpdate GuardCoordinates
open SuperpermutationUpperBound.Transport
variable {α : Type} [DecidableEq α] {M d r h : Nat} [NeZero M]

/-- Exact stationary rank at an arbitrary position in a native block,
before the mobile is inserted. -/
theorem stationary_erased (F : Frame α d M) (keep : α → Bool)
    (x : Fin M) (z : α) (mem : z∈block F.bg F.res F.cuts x) :
    erasedRank keep z F.stationary =
      (univ.filter fun s => s.val<x.val ∧ keep (F.bg s)=true).card+
      (univ.filter fun i => (F.cuts i).val<x.val ∧ keep (F.res i)=true).card+
      erasedRank keep z (block F.bg F.res F.cuts x) := by
  let A := (univ : Finset (Fin M)).filter fun s => s.val<x.val ∧ keep (F.bg s)=true
  let C := (univ : Finset (Fin (d+2))).filter fun i => (F.cuts i).val<x.val ∧ keep (F.res i)=true
  let before := ((List.finRange M).take x.val).flatMap (block F.bg F.res F.cuts)
  let part := block F.bg F.res F.cuts x
  let tail := ((List.finRange M).drop (x.val+1)).flatMap (block F.bg F.res F.cuts)
  have split : F.stationary=before++(part++tail) := (render_split _ _ _ x).trans (List.append_assoc ..)
  have nd := F.stationary_nodup
  rw [split] at nd
  have np := List.nodup_append.mp nd
  have no : z∉before := fun hz => np.2.2 z hz z (List.mem_append_left _ mem) rfl
  let re : Fin (d+2) ↪ α := ⟨F.res,F.label.injective.comp (Option.some_injective _)⟩
  have dis : Disjoint (A.map F.bg) (C.map re) := by
    apply Finset.disjoint_left.mpr
    intro v hv hc; obtain ⟨s,_,rfl⟩ := mem_map.mp hv; obtain ⟨i,_,eq⟩ := mem_map.mp hc
    exact F.separate (some i) s eq
  have oldmem (s : Fin M) : s∈(List.finRange M).take x.val ↔ s.val<x.val :=
    (List.mem_take_iff_idxOf_lt (List.mem_finRange s)).trans (by simp)
  have names : (before.filter keep).toFinset=A.map F.bg∪C.map re := by
    ext v
    simp only [List.mem_toFinset,List.mem_filter,before,List.mem_flatMap,oldmem,mem_block,
      mem_union,mem_map,A,C,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨s,small,⟨i,rfl,rfl⟩ | rfl⟩,yes⟩
      · exact Or.inr ⟨i,⟨small,yes⟩,rfl⟩
      · exact Or.inl ⟨s,⟨small,yes⟩,rfl⟩
    · rintro (⟨s,⟨small,yes⟩,rfl⟩|⟨i,⟨small,yes⟩,rfl⟩)
      · exact ⟨⟨s,small,Or.inr rfl⟩,yes⟩
      · exact ⟨⟨F.cuts i,small,Or.inl ⟨i,rfl,rfl⟩⟩,yes⟩
  have prefixCount : (before.filter keep).length=A.card+C.card := by
    rw [← List.toFinset_card_of_nodup (np.1.filter _),names,card_union_of_disjoint dis,card_map,card_map]
  rw [split,rank_right _ _ _ _ no,rank_left _ _ _ _ mem,prefixCount]

/-- A foreign erasure splits the rank in the current frame into a
background-prefix count and a stationary-slot count. Only a resident in
the endpoint block and the current mobile can precede the named symbol
in addition to these counts. -/
theorem erased_prefix (F : Frame α d M) (raw : RawGeometry r h F.shape) (keep : α → Bool)
    (x : Fin M) (z : α) (mem : z∈block F.bg F.res F.cuts x) :
    ∃ e≤2, erasedRank keep z F.anchored =
      (univ.filter fun s => s.val<x.val ∧ keep (F.bg s)=true).card+
      (univ.filter fun i => (F.cuts i).val<x.val ∧ keep (F.res i)=true).card+e := by
  let A := (univ : Finset (Fin M)).filter fun s => s.val<x.val ∧ keep (F.bg s)=true
  let C := (univ : Finset (Fin (d+2))).filter fun i => (F.cuts i).val<x.val ∧ keep (F.res i)=true
  let part := block F.bg F.res F.cuts x
  have off : erasedRank keep z part≤1 := by
    have lt := List.idxOf_lt_length_iff.mpr mem
    have short : part.length≤2 := by
      by_cases occupied : ∃ i, F.cuts i=x
      · obtain ⟨i,rfl⟩ := occupied
        simp [part,target_block _ _ _ (F.cuts_injective raw) i]
      · have empty : ∀ i, F.cuts i≠x := by simpa using occupied
        simp [part,block,controlsAt_empty _ _ empty]
    change part.idxOf z<part.length at lt
    have h := List.length_filter_le keep (part.take (part.idxOf z))
    rw [List.length_take] at h
    unfold erasedRank; omega
  have total : erasedRank keep z F.stationary = A.card+C.card+erasedRank keep z part :=
    F.stationary_erased keep x z mem
  have apart : F.label none≠z := fun eq => F.mobile_absent
    (eq ▸ (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,mem⟩ : z∈F.stationary))
  obtain ⟨b,hb⟩ := erased_insertion keep F.stationary (F.label none) z apart (F.gap%F.stationary.length)
  change erasedRank keep z F.anchored=_ at hb
  let e := if b then (keep (F.label none)).toNat else 0
  have e1 : e≤1 := by cases b <;> cases hz : keep (F.label none) <;> simp [e,hz]
  refine ⟨erasedRank keep z part+e,by omega,?_⟩
  change erasedRank keep z F.anchored=A.card+C.card+_; rw [hb,total]; omega

end Round4.RendererRanks.Frame

