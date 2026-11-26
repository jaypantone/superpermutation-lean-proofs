import Round4.NativePrefixes

namespace Round4.RendererRanks
open Finset Round4.Catalogue
variable {M d r h D : Nat} [NeZero M]

/-- When a point crosses a fixed prefix boundary under a small signed
displacement it began near that boundary or near the circular seam. -/
private theorem crossing (z x : ZMod M) (e : ℤ) (le : |e|≤(D:ℤ))
    (different : ¬(z.val<x.val ↔ (z+e).val<x.val)) :
    (∃ b : ℤ, |b|≤(D:ℤ) ∧ z-x=b) ∨ ∃ b : ℤ, |b|≤(D:ℤ) ∧ z-0=b := by
  have zv := z.val_lt
  have ev := abs_le.mp le
  by_cases below : (z.val:ℤ)+e<0
  · right; exact ⟨z.val,by rw [abs_of_nonneg (by positivity)]; omega,by simp⟩
  by_cases above : (M:ℤ)≤z.val+e
  · right; refine ⟨(z.val:ℤ)-M,by rw [abs_le]; omega,by simp⟩
  have inside : (((z+e).val:Nat):ℤ)=z.val+e := by
    have eq : z+e=(((z.val:ℤ)+e:ℤ):ZMod M) := by simp
    rw [eq,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
  left; refine ⟨(z.val:ℤ)-x.val,?_,by simp⟩
  rw [abs_le]; omega

private def near (q : Shape (d+1) M) (t b : ZMod M) (D : Nat) : Finset (Fin (d+2)) :=
  univ.filter fun i => (((q i).val:ZMod M)+t)-b ∈ signedBox M D

private theorem near_one {q : Shape (d+1) M} (raw : RawGeometry r h q) (t b : ZMod M)
    (room : 2*(D:ℤ)≤6*((1000000*r^2:Nat):ℤ)+20) : (near q t b D).card≤1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  have val (i) (hi : i∈near q t b D) :
      ∃ e : ℤ, |e|≤(D:ℤ) ∧ ((q i).val:ZMod M)+t-b=e := by
    obtain ⟨e,inbox,eq⟩ := mem_image.mp (mem_filter.mp hi).2
    exact ⟨e,abs_le.mpr (mem_Icc.mp inbox),eq.symm⟩
  obtain ⟨e,le,he⟩ := val i hi
  obtain ⟨f,lf,hf⟩ := val j hj
  apply raw.zeroSeparated i j ne (f-e) ((abs_sub ..).trans (by linarith))
  push_cast; linear_combination hf-he

/-- The number of kept stationary slots before any fixed background site
changes by at most two between the reference and the witnessed row.
This holds for any subset of the slots, including omission of the shared one. -/
theorem slot_count_stable {q : Shape (d+1) M} (raw : RawGeometry r h q)
    (t x : ZMod M) (e : Fin (d+2) → ℤ) (le : ∀ i, |e i|≤(D:ℤ))
    (keep : Fin (d+2) → Bool) (room : 2*(D:ℤ)≤6*((1000000*r^2:Nat):ℤ)+20) :
    let base (i : Fin (d+2)) := ((q i).val:ZMod M)+t
    let A := univ.filter fun i => (base i).val<x.val ∧ keep i=true
    let C := univ.filter fun i => (base i+e i).val<x.val ∧ keep i=true
    |(C.card:ℤ)-A.card|≤2 := by
  intro base A C
  let edges := near q t x D ∪ near q t 0 D
  have n : edges.card≤2 := (card_union_le ..).trans (Nat.add_le_add (near_one raw t x room) (near_one raw t 0 room))
  have changed (i) (notSame : ¬((base i).val<x.val ↔ (base i+e i).val<x.val)) : i∈edges := by
    rcases crossing (base i) x (e i) (le i) notSame with ⟨b,hb,eq⟩ | ⟨b,hb,eq⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq ▸ mem_signedBox _ _ hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq ▸ mem_signedBox _ _ hb⟩)
  have ac : A ⊆ C∪edges := by
    intro i hi
    obtain ⟨lt,yes⟩ := (mem_filter.mp hi).2
    by_cases hit : (base i+e i).val<x.val
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hit,yes⟩)
    · exact mem_union_right _ (changed i (fun eq => hit (eq.mp lt)))
  have ca : C ⊆ A∪edges := by
    intro i hi
    obtain ⟨lt,yes⟩ := (mem_filter.mp hi).2
    by_cases hit : (base i).val<x.val
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hit,yes⟩)
    · exact mem_union_right _ (changed i (fun eq => hit (eq.mpr lt)))
  have lo := (card_le_card ac).trans (card_union_le ..)
  have hi := (card_le_card ca).trans (card_union_le ..)
  rw [abs_le]; omega

end Round4.RendererRanks

