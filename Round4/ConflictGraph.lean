import Round4.ConflictCells

namespace Round4.Catalogue
open Finset
variable {M nOrd L g : Nat} [NeZero M]

/-- The two proper prefix sets agree on all but one physical site after
translation. A full match is included by deleting the same physical site. -/
def PositionalConflict (q v : Shape nOrd M) : Prop :=
  ∃ (p t : Prefix nOrd) (S : Finset (ZMod M)) (a b x z : ZMod M),
    x ∉ S ∧ z ∉ S ∧ fullSites q p.mask a = insert x S ∧ fullSites v t.mask b = insert z S

theorem conflict_of_full_match {q v : Shape nOrd M} (hq : GapShape g q)
    (p t : Prefix nOrd) (a b : ZMod M) (same : fullSites q p.mask a = fullSites v t.mask b) :
    PositionalConflict q v := by
  have mark : a ∈ fullSites q p.mask a := by
    have h : site q p.mask a 0 ∈ fullSites q p.mask a := mem_image.mpr ⟨0, mem_univ _,rfl⟩
    rwa [site_mark hq] at h
  let S := (fullSites q p.mask a).erase a
  have full : fullSites q p.mask a = insert a S := (insert_erase mark).symm
  exact ⟨p,t,S,a,b,a,a,by simp [S],by simp [S],full,same.symm.trans full⟩

omit [NeZero M] in
theorem full_shift (q : Shape nOrd M) (δ) (y u : ZMod M) :
    (fullSites q δ y).image (· + u) = fullSites q δ (y+u) := by
  rw [fullSites,fullSites,image_image]
  apply image_congr
  intro i _
  change site q δ y i + u = site q δ (y+u) i
  unfold site; abel

private theorem omitted_source {q v : Shape nOrd M} (hq : GapShape g q)
    (raw : Finset (Shape nOrd M)) (mem : v ∈ raw) (p t : Prefix nOrd) (S : Finset (ZMod M))
    (a b x z : ZMod M) (fa : fullSites q p.mask a = insert x S)
    (fb : fullSites v t.mask b = insert z S) (absent : a ∉ S) (fresh : z ∉ S) :
    v ∈ markedNeighbours raw q := by
  have m : site q p.mask a 0 ∈ fullSites q p.mask a := mem_image.mpr ⟨0,mem_univ _,rfl⟩
  rw [site_mark hq,fa] at m
  obtain rfl := (mem_insert.mp m).resolve_right absent
  let S' := S.image (· + -a)
  have translate (c : ZMod M) (hc : c ∉ S) : c + -a ∉ S' := by
    intro hm; obtain ⟨v,hv,he⟩ := mem_image.mp hm; exact hc ((add_right_cancel he) ▸ hv)
  have zero : 0 ∉ S' := by simpa using translate a absent
  have src := congrArg (Finset.image (· + -a)) fa
  rw [full_shift,image_insert,add_neg_cancel] at src
  have so : observation q p = S' := by
    change (fullSites q p.mask 0).erase 0 = S'
    rw [src,Finset.erase_insert zero]
  refine mem_markedNeighbours.mpr ⟨mem,p,t,b + -a,z + -a,so ▸ translate z fresh,?_⟩
  rw [so,← full_shift,fb,image_insert]

/-- All cross-cell conflicts have an endpoint with erased mark. We may
charge both orientations when both marks are erased, since each vertex's
own outgoing bound already includes all such targets. -/
theorem conflict_has_orientation {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (hL : 0 < L) (bq : Binned L q) (bv : Binned L v)
    (clean : ¬Exceptional (g+1) q) (cross : cell L q ≠ cell L v)
    (raw : Finset (Shape nOrd M)) (mq : q ∈ raw) (mv : v ∈ raw) (conflict : PositionalConflict q v) :
    v ∈ markedNeighbours raw q ∨ q ∈ markedNeighbours raw v := by
  obtain ⟨p,t,S,a,b,x,z,fx,fz,fa,fb⟩ := conflict
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · by_cases eq : a = b
      · subst b; exact (cross (equal_marks_same_cell hq hv hg hL bq bv _ _ S a x z fa fb fx fz)).elim
      · exact (clean (unequal_marks_exception hq hv hg _ _ S a b x z fa fb fx fz ha hb eq)).elim
    · exact Or.inr (omitted_source hv raw mq t p S b a z x fb fa hb fx)
  · exact Or.inl (omitted_source hq raw mv p t S a b x z fa fb ha fz)

noncomputable def crossEdges (L : Nat) (raw : Finset (Shape nOrd M)) (q : Shape nOrd M) : Finset (Shape nOrd M) :=
  (markedNeighbours raw q).filter fun v => cell L v ≠ cell L q

theorem cross_graph {raw : Finset (Shape nOrd M)} (geom : ∀ q ∈ raw, GapShape g q)
    (bins : ∀ q ∈ raw, Binned L q) (clean : ∀ q ∈ raw, ¬Exceptional (g+1) q)
    (hg : 0 < g) (hL : 0 < L) (odd : Odd nOrd) (pad : Nat.ModEq ((nOrd+2)*nOrd) M (nOrd+2)) :
    (∀ q, (crossEdges L raw q).card < 12*(nOrd+2)^2) ∧
    ∀ q ∈ raw, ∀ v ∈ raw, cell L q ≠ cell L v → PositionalConflict q v →
      v ∈ crossEdges L raw q ∨ q ∈ crossEdges L raw v := by
  constructor
  · intro q
    have ⟨cap,lt⟩ := marked_degree raw geom hg (degree_unit_of_padding odd pad) q
    exact lt_of_le_of_lt (card_le_card (filter_subset ..)) (lt_of_le_of_lt cap lt)
  · intro q mq v mv cross conflict
    rcases conflict_has_orientation (geom q mq) (geom v mv) hg hL (bins q mq) (bins v mv)
      (clean q mq) cross raw mq mv conflict with a|b
    · exact Or.inl (mem_filter.mpr ⟨a,Ne.symm cross⟩)
    · exact Or.inr (mem_filter.mpr ⟨b,cross⟩)

end Round4.Catalogue
