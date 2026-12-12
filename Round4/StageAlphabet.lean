import Round4.SurvivorContours
import Round4.GuardBackgrounds

namespace Round4.AffineBlocks
open Finset Round4.GuardSampling SuperpermutationUpperBound
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {M m d : Nat} [NeZero M] [NeZero m]
variable {x : Fin (d+3) ≃ Option K}

structure StageAlphabet (x : Fin (d+3) ≃ Option K) (controls old : List Nat) (M : Nat) [NeZero M] where
  embed : Point (d+3) K ↪ Nat
  oldHead : Nat
  bg : ∀ a : Line K, (Guards x a ↪ Sites M) → Fin M ↪ Nat
  anchor : ∀ a w, bg a w 0=oldHead
  guards : ∀ a w g, bg a w (site w g)=embed g.val
  apart : ∀ a w c i, embed (point x a c)≠bg a w i
  support : ∀ a w z, z∈controls++old ↔ (∃ i, bg a w i=z) ∨ ∃ c, embed (point x a c)=z
  active : ∀ p, embed p∈controls
  projection : ∀ a w, CyclicEq old (((List.finRange M).map (bg a w)).filter (fun z => decide (z∉controls)))

/-- A single fixed old circular order and one fixed labelling of the grid
suffice for all lines, all guard placements and all catalogue outcomes. -/
theorem stage_alphabet (controls old : List Nat) (hm : old.length=m) (nd : (controls++old).Nodup)
    (width : controls.length=(d+3)*Fintype.card K) (st : ∀ a : Line K, M=m+Fintype.card (Guards x a)) :
    Nonempty (StageAlphabet x controls old M) := by
  classical
  obtain ⟨cn,on,dist⟩ := List.nodup_append.mp nd
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Point (d+3) K)=controls.length by simp [Point,width])
  let name : Point (d+3) K ↪ Nat := ⟨fun i => controls.get (e i),fun _ _ eq => e.injective (cn.get_inj_iff.mp eq)⟩
  let o : Fin m ↪ Nat := ⟨fun i => old.get (i.cast hm.symm),fun _ _ eq => Fin.ext (congrArg (fun i : Fin old.length => i.val) (on.get_inj_iff.mp eq))⟩
  have grid z : z∈controls ↔ ∃ p, name p=z := by
    constructor
    · intro h; obtain ⟨i,hi⟩ := List.get_of_mem h; exact ⟨e.symm i,by simpa [name] using hi⟩
    · rintro ⟨p,rfl⟩; exact List.get_mem ..
  have oldNames z : z∈old ↔ ∃ i, o i=z := by
    constructor
    · intro h; obtain ⟨i,hi⟩ := List.get_of_mem h
      exact ⟨i.cast hm,by simpa [o] using hi⟩
    · rintro ⟨i,rfl⟩; exact List.get_mem ..
  have dis (p) (i) : name p≠o i := dist _ ((grid _).mpr ⟨p,rfl⟩) _ ((oldNames _).mpr ⟨i,rfl⟩)
  let keep (z : Nat) := decide (z∉controls)
  have ko i : keep (o i)=true := by
    apply decide_eq_true; rintro mem
    obtain ⟨p,hp⟩ := (grid _).mp mem; exact dis p i hp
  have whole : (List.finRange m).map o=old := by
    apply List.ext_getElem (by simp [hm]); intro i hi hj; simp [o]
  have background (a : Line K) (w : Guards x a ↪ Sites M) := anchored_background w (st a) o
    (Function.Embedding.subtype _ |>.trans name) (fun j i => dis j.val i) keep ko
    (fun j => decide_eq_false (by simpa using (grid _).mpr ⟨j.val,rfl⟩))
  choose bg anchor labels projection membership using background
  refine ⟨⟨name,o 0,bg,anchor,labels,?_,?_,fun p => (grid _).mpr ⟨p,rfl⟩,?_⟩⟩
  · intro a w c i eq
    have appears := (membership a w _).mp ⟨i,eq.symm⟩
    rcases appears with ⟨j,hj⟩|⟨p,hp⟩
    · exact dis _ j hj.symm
    · have same : p.val=point x a c := name.injective hp
      exact (mem_compl.mp p.property) (same ▸ mem_map.mpr ⟨c,mem_univ _,rfl⟩)
  · intro a w z; rw [List.mem_append,grid,oldNames,membership]
    constructor
    · rintro (⟨p,rfl⟩|old_)
      · by_cases hit : p∈block x a
        · obtain ⟨c,_,hc⟩ := mem_map.mp hit; exact Or.inr ⟨c,congrArg name hc⟩
        · exact Or.inl (Or.inr ⟨⟨p,mem_compl.mpr hit⟩,rfl⟩)
      · exact Or.inl (Or.inl old_)
    · rintro ((old_|⟨p,hp⟩)|⟨c,hc⟩)
      · exact Or.inr old_
      · exact Or.inl ⟨p.val,hp⟩
      · exact Or.inl ⟨point x a c,hc⟩
  · intro a w; have eq := (projection a w).trans whole
    exact ⟨⟨0,by rw [hm]; exact NeZero.pos m⟩,by simpa only [List.rotateLeft_zero] using eq.symm⟩

end Round4.AffineBlocks

