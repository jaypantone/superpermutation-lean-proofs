import Round4.SeparatedPopulation

namespace Round4.Catalogue
open Finset
attribute [local instance 10] Classical.propDecidable
variable {M d r h J : Nat} [NeZero M]

/-- Sorting permutes the completed labels, fixes the anchor and preserves
both kinds of modular separation. -/
theorem sorted_separation {w : Fin d → ZMod M} {q : Shape (d+1) M} {π}
    (sep : SeparatedDraw r w) (spells : Spells w q π) (anchor : q 0=0) :
    let L : Nat := 1000000*r^2
    (∀ i j, i≠j → ∀ e : ℤ, |e|≤6*(L:ℤ)+20 →
      ((q j).val:ZMod M)-(q i).val ≠ e) ∧ Separated L q ∧
    (∀ i j, i≠j → ∀ a : ZMod M, a=1 ∨ a = -((d+1:Nat):ZMod M) →
      ∀ e : ℤ, |e|≤1024*(r:ℤ)^3 → a*(((q i).val:ZMod M)-(q j).val)≠e) := by
  let lift := (finSuccEquiv (d+1)).trans ((Equiv.optionCongr π).trans (finSuccEquiv (d+1)).symm)
  have site (i) : ((q (lift i)).val:ZMod M)=labelledSite w i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [lift,anchor,labelledSite]
    · simpa [lift,labelledSite] using spells j
  let L : Nat := 1000000*r^2
  have unscaled (a b c t) (nontriv : NontrivialDiff a b c t) (e : ℤ) (he : |e| ≤ 6*(L:ℤ)+20) :
      ((q a).val:ZMod M)-(q b).val-((q c).val-(q t).val)≠e := by
    intro equal
    apply sep.1
    refine ⟨lift.symm a,lift.symm b,lift.symm c,lift.symm t,?_,?_⟩
    · simpa [NontrivialDiff] using nontriv
    · simp only [← site,lift.apply_symm_apply,equal]
      apply mem_signedBox; exact_mod_cast he
  refine ⟨?_,?_,?_⟩
  · intro i j ne e he eq
    apply unscaled j i 0 0 (by
      rintro (⟨same,_⟩|⟨a,b⟩)
      · exact ne same.symm
      · exact ne (b.trans a.symm)) e he
    simpa using eq
  · intro a b c t ab ct e he eq
    by_contra no
    exact unscaled a b c t (fun ht => ht.elim (fun h => ab h.1) no) e he eq
  · intro i j ij a choice e he eq
    have hit : ScaledHit (1024*r^3) a w := by
      refine ⟨lift.symm i,lift.symm j,lift.symm.injective.ne ij,?_⟩
      simp only [← site,lift.apply_symm_apply,eq]; apply mem_signedBox; exact_mod_cast he
    rcases choice with rfl|rfl; exact sep.2.1 hit; exact sep.2.2 hit

/-- Section 1 raw geometry apart from prefix discrepancy. The wrap upper
bound and both scaled separations are retained for the later screens. -/
structure RawGeometry (r h : Nat) (q : Shape (d+1) M) : Prop where
  coding : CodingShape (h-1) (1000000*r^2) q
  sorted : StrictMono q
  wrapRange : h ≤ M-(q (Fin.last (d+1))).val ∧ M-(q (Fin.last (d+1))).val ≤ 2*h
  smallGaps : ∀ i : Fin (d+1), (q i.succ).val-(q i.castSucc).val ≤ h-30*r
  zeroSeparated : ∀ i j, i≠j → ∀ e : ℤ, |e|≤6*((1000000*r^2:Nat):ℤ)+20 →
    ((q j).val:ZMod M)-(q i).val ≠ e
  scaled : ∀ i j, i≠j → ∀ a : ZMod M, a=1 ∨ a = -((d+1:Nat):ZMod M) →
    ∀ e : ℤ, |e|≤1024*(r:ℤ)^3 → a*(((q i).val:ZMod M)-(q j).val) ≠ e

theorem sorted_raw_geometry {w : Fin d → ZMod M} (s : SampleScale r M d h J)
    (dw : w ∈ truncatedDraws M J d) (pre : Preliminary r h J w) (sep : SeparatedDraw r w) :
    ∃ q : Shape (d+1) M, RawGeometry r h q ∧ ∃ π, Spells w q π := by
  obtain ⟨inj,noMark⟩ := separated_labels sep
  obtain ⟨q,π,sorted,anchor,sum,spells⟩ := sorted_sample w inj noMark
  obtain ⟨lo,hi,gaps,interior,clean⟩ := preliminary_sorted s dw pre inj sorted spells
  obtain ⟨zeroSep,pairSep,scaled⟩ := sorted_separation sep spells anchor
  have dr : d+1+2=r := by have := s.labels; omega
  have gap : 30*(d+1+2)≤h := by
    by_contra! small
    have zero : h-30*r=0 := Nat.sub_eq_zero_of_le (dr ▸ small.le)
    have t := gaps 0
    have lt : (q (0 : Fin (d+1)).castSucc).val < (q (0 : Fin (d+1)).succ).val := sorted Fin.castSucc_lt_succ
    omega
  have code := codingShape_of_raw_tests q sorted anchor sum lo (by simpa [dr] using gaps) gap zeroSep pairSep
    (by
      intro i nz; obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero nz
      simpa only [dr] using interior j) clean
  exact ⟨q,⟨code,sorted,⟨lo,hi⟩,gaps,zeroSep,scaled⟩,π,spells⟩

/-- Counting interface for the remaining prefix-discrepancy test. The
same additional test is used when selecting draws and sorted shapes. -/
theorem counted_raw (s : SampleScale r M d h J) (div : r ∣ M) (big : 1000000000000*r^6 ≤ M)
    (unit : IsUnit ((d+1:Nat):ZMod M)) (mass : 0.976/(3*(r:ℝ)) ≤ ((J:ℝ)/M)^d)
    (drawTest : (Fin d → ZMod M) → Prop) (shapeTest : Shape (d+1) M → Prop)
    [DecidablePred drawTest] [DecidablePred shapeTest]
    (loss : (((truncatedDraws M J d).filter fun w => ¬drawTest w).card:ℝ) ≤ (J:ℝ)^d/9)
    (transfer : ∀ w q π, w ∈ truncatedDraws M J d → Preliminary r h J w →
      RawGeometry r h q → Spells w q π → drawTest w → shapeTest q) :
    let raw := univ.filter (fun q : Shape (d+1) M => RawGeometry r h q ∧ shapeTest q)
    M^d ≤ 7*r*(d+1).factorial*raw.card := by
  classical
  let D := truncatedDraws M J d
  let E := D.filter fun w => Preliminary r h J w ∧ SeparatedDraw r w
  let G := E.filter drawTest
  let B := D.filter fun w => ¬drawTest w
  let raw := univ.filter (fun q : Shape (d+1) M => RawGeometry r h q ∧ shapeTest q)
  have cover : E ⊆ G∪B := by
    intro w hw; by_cases t : drawTest w
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,t⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1,t⟩)
  have size := (card_le_card cover).trans (card_union_le G B)
  have realSize := (Nat.cast_le (α := ℝ)).mpr size; push_cast at realSize
  have plenty : 0.60*(J:ℝ)^d ≤ (E.card:ℝ) := separated_population s div big unit
  change (B.card:ℝ)≤_ at loss
  have sort := sorted_population_count G raw (by
    intro w hw
    obtain ⟨e,t⟩ := mem_filter.mp hw; obtain ⟨dw,pre,sep⟩ := mem_filter.mp e
    obtain ⟨q,geom,π,spells⟩ := sorted_raw_geometry s dw pre sep
    exact ⟨q,mem_filter.mpr ⟨mem_univ _,geom,transfer w q π dw pre geom spells t⟩,π,spells⟩)
  have rp : 0<(r:ℝ) := by have := s.roles; exact_mod_cast (show 0<r by omega)
  have mp : 0<(M:ℝ) := by have := s.J_pos; have := s.cutoff; exact_mod_cast (show 0<M by omega)
  have g : (0.60-1/9)*(J:ℝ)^d ≤ (G.card:ℝ) := by linarith
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at mass
  have sufficient : (M:ℝ)^d ≤ 7*r*G.card := by
    nlinarith [mul_le_mul_of_nonneg_left g rp.le,show 0≤(M:ℝ)^d by positivity]
  change M^d≤7*r*(d+1).factorial*raw.card
  calc
    M^d ≤ 7*r*G.card := by exact_mod_cast sufficient
    _ ≤ 7*r*(raw.card*(d+1).factorial) := Nat.mul_le_mul_left _ sort
    _ = _ := by ring

end Round4.Catalogue
