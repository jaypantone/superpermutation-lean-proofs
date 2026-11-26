import Round4.MeetingWindows

namespace Round4.AffineBlocks
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {d : Nat}
variable {x : Fin (d+3) ↪ K} {a : Line K}

noncomputable def foreignGuards (b : Neighbour x a) := univ.map (privateGuards b)

private theorem on_foreign (b : Neighbour x a) (z : Fin (d+2)) :
    (privateGuards b z).val∈block x b.val := mem_map.mpr ⟨_,mem_univ _,rfl⟩

/-- Two different neighbours can share at most one of the indices in a
fixed neighbour's private guard list. -/
theorem one_other (b c : Neighbour x a) (ne : b≠c) :
    (univ.filter (fun j => privateGuards b j∈foreignGuards c)).card≤1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have common (z) (hz : z∈univ.filter (fun l => privateGuards b l∈foreignGuards c)) :
      (privateGuards b z).val∈block x b.val∩block x c.val := by
    obtain ⟨v,_,eq⟩ := mem_map.mp (mem_filter.mp hz).2
    exact mem_inter.mpr ⟨on_foreign b z,(congrArg Subtype.val eq) ▸ on_foreign c v⟩
  have eq := card_le_one.mp (overlap x b.val c.val (fun e => ne (Subtype.ext e))) _ (common i hi) _ (common j hj)
  exact (privateGuards b).injective (Subtype.ext eq)

/-- Private guards reserved for one of sixteen distinct meeting blocks.
All other fifteen native/gap events ignore these sites. -/
theorem reserve_private (blocks : Fin 16 ↪ Neighbour x a) (i : Fin 16) :
    ∃ fresh : Finset (Fin (d+2)), d+3≤fresh.card+16 ∧
      ∀ l∈fresh, ∀ j, j≠i → privateGuards (blocks i) l∉foreignGuards (blocks j) := by
  classical
  let old (j) := univ.filter (fun l => privateGuards (blocks i) l∈foreignGuards (blocks j))
  let gone := (univ.erase i).biUnion old
  have limit : gone.card≤15 := (card_biUnion_le_card_mul _ old 1 (fun j hj =>
    one_other _ _ (blocks.injective.ne (Ne.symm (ne_of_mem_erase hj))))).trans (by simp)
  refine ⟨goneᶜ,?_,?_⟩
  · rw [card_compl,Fintype.card_fin]; omega
  · intro l hl j ne inside
    exact (mem_compl.mp hl) (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,inside⟩⟩)

end Round4.AffineBlocks

