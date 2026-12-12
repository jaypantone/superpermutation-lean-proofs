import Round4.SeparatedPopulation

namespace Round4.Catalogue
open Finset
attribute [local instance 10] Classical.propDecidable
variable {M d r h J : Nat} [NeZero M]

def Centered (t : ℕ) (q : Shape (d+1) M) : Prop :=
  ∃ pos : Bool → Fin (d+2), pos false ≠ pos true ∧
    ∀ (p : Bool) b c u, NontrivialDiff (pos p) b c u → ∀ e : ℤ, |e| ≤ (t:ℤ) →
      ((q (pos p)).val:ZMod M)-(q b).val-((q c).val-(q u).val) ≠ e

/-- Sorting permutes the completed labels and fixes the anchor. -/
structure SeedSeparation (r : Nat) (q : Shape (d+1) M) : Prop where
  narrow : Centered 32 q
  double : ∀ a c, NontrivialDiff a 0 c a → ∀ e : ℤ, |e| ≤ 6*(1000000*(r:ℤ))+32 →
    ((q a).val:ZMod M)-(q 0).val-((q c).val-(q a).val) ≠ e
  scaled : ∀ i j, i≠j → ∀ a : ZMod M, a=1 ∨ a = -((d+1:Nat):ZMod M) →
    ∀ e : ℤ, |e|≤2^70*(radial r:ℤ) → a*(((q i).val:ZMod M)-(q j).val)≠e

theorem sorted_separation {w : Fin d → ZMod M} {q : Shape (d+1) M} {π}
    (sep : SeparatedDraw r w) (spells : Spells w q π) (anchor : q 0=0) :
    SeedSeparation r q := by
  let lift := (finSuccEquiv (d+1)).trans ((Equiv.optionCongr π).trans (finSuccEquiv (d+1)).symm)
  have site (i) : ((q (lift i)).val:ZMod M)=labelledSite w i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [lift,anchor,labelledSite]
    · simpa [lift,labelledSite] using spells j
  constructor
  · let pole (p : Bool) : Fin (d+2) := if p then (0 : Fin (d+1)).succ else 0
    refine ⟨fun p => lift (pole p),lift.injective.ne (by simp [pole]),?_⟩
    intro p b c t nontriv e he eq
    apply sep.1.1
    refine ⟨p,lift.symm b,lift.symm c,lift.symm t,?_,?_⟩
    · change NontrivialDiff (pole p) _ _ _
      have inj := lift.symm.injective
      have test : NontrivialDiff (lift.symm (lift (pole p))) (lift.symm b) (lift.symm c) (lift.symm t) := by
        simpa only [NontrivialDiff,inj.eq_iff] using nontriv
      simpa only [lift.symm_apply_apply] using test
    · change labelledSite w (pole p) - _ - _ ∈ _
      simp only [← site,lift.apply_symm_apply,eq]
      apply mem_signedBox; exact_mod_cast he
  · intro a c nontriv e he equal
    apply sep.1.2
    have l0 : lift.symm 0 = 0 := by
      apply lift.injective
      rw [lift.apply_symm_apply]
      simp [lift]
    refine ⟨lift.symm a,lift.symm c,?_,?_⟩
    · have p : NontrivialDiff (lift.symm a) (lift.symm 0) (lift.symm c) (lift.symm a) := by
        simpa [NontrivialDiff] using nontriv
      rwa [l0] at p
    · have z : lift 0 = 0 := by simp [lift]
      simp only [← site,lift.apply_symm_apply,z,equal]
      apply mem_signedBox; exact_mod_cast he
  · intro i j ij a choice e he eq
    have hit : ScaledHit (2^70*radial r) a w := by
      refine ⟨lift.symm i,lift.symm j,lift.symm.injective.ne ij,?_⟩
      simp only [← site,lift.apply_symm_apply,eq]; apply mem_signedBox; exact_mod_cast he
    rcases choice with rfl|rfl; exact sep.2.1 hit; exact sep.2.2 hit

/-- Section 1 raw geometry apart from prefix discrepancy. The wrap upper
bound and both scaled separations are retained for the later screens. -/
structure RawGeometry (r h : Nat) (q : Shape (d+1) M) : Prop where
  coding : CodingShape (h-1) (1000000*r) q
  sorted : StrictMono q
  wrapRange : h ≤ M-(q (Fin.last (d+1))).val ∧ M-(q (Fin.last (d+1))).val ≤ 2*h
  smallGaps : ∀ i : Fin (d+1), (q i.succ).val-(q i.castSucc).val ≤ h-29*r
  zeroSeparated : ∀ i j, i≠j → ∀ e : ℤ, |e|≤6*((1000000*r:Nat):ℤ)+20 →
    ((q j).val:ZMod M)-(q i).val ≠ e
  scaled : ∀ i j, i≠j → ∀ a : ZMod M, a=1 ∨ a = -((d+1:Nat):ZMod M) →
    ∀ e : ℤ, |e|≤2^68*(radial r:ℤ) → a*(((q i).val:ZMod M)-(q j).val) ≠ e

  pins : Centered 20 q

/-- We draw zero-sum seeds with a little unused room in every inequality. -/
structure SeedGeometry (r h : Nat) (q : Shape (d+1) M) : Prop where
  sorted : StrictMono q
  anchor : q 0=0
  sum : (∑ i, ((q i).val : ZMod M)) = 0
  wrapRange : h ≤ M-(q (Fin.last (d+1))).val ∧ M-(q (Fin.last (d+1))).val ≤ 2*h
  smallGaps : ∀ i : Fin (d+1), (q i.succ).val-(q i.castSucc).val ≤ h-30*r
  margins : ∀ i : Fin (d+1), let v := (q i.succ).val
    9 < v%(1000000*r) ∧ v%(1000000*r)+9 < 1000000*r ∧ v+9<M
  clean : ¬WideException h q
  sep : SeedSeparation r q

theorem sorted_raw_geometry {w : Fin d → ZMod M} (s : SampleScale r M d h J)
    (dw : w ∈ truncatedDraws M J d) (pre : Preliminary r h J w) (sep : SeparatedDraw r w) :
    ∃ q : Shape (d+1) M, SeedGeometry r h q ∧ ∃ π, Spells w q π := by
  obtain ⟨inj,noMark⟩ := separated_labels sep
  obtain ⟨q,π,sorted,anchor,sum,spells⟩ := sorted_sample w inj noMark
  obtain ⟨lo,hi,gaps,interior,clean⟩ := preliminary_sorted s dw pre inj sorted spells
  exact ⟨q,⟨sorted,anchor,sum,⟨lo,hi⟩,gaps,interior,clean,sorted_separation sep spells anchor⟩,π,spells⟩

/-- Counting interface for the remaining prefix-discrepancy test. The
same additional test is used when selecting draws and sorted shapes. -/
theorem counted_raw (s : SampleScale r M d h J) (div : r ∣ M) (big : 2^120*r^2*radial r ≤ M)
    (unit : IsUnit ((d+1:Nat):ZMod M)) (mass : 0.976/(3*(r:ℝ)) ≤ ((J:ℝ)/M)^d)
    (drawTest : (Fin d → ZMod M) → Prop) (shapeTest : Shape (d+1) M → Prop)
    [DecidablePred drawTest] [DecidablePred shapeTest]
    (loss : (((truncatedDraws M J d).filter fun w => ¬drawTest w).card:ℝ) ≤ (J:ℝ)^d/9)
    (transfer : ∀ w q π, w ∈ truncatedDraws M J d → Preliminary r h J w →
      SeedGeometry r h q → Spells w q π → drawTest w → shapeTest q) :
    let raw := univ.filter (fun q : Shape (d+1) M => SeedGeometry r h q ∧ shapeTest q)
    M^d ≤ 7*r*(d+1).factorial*raw.card := by
  classical
  let D := truncatedDraws M J d
  let E := D.filter fun w => Preliminary r h J w ∧ SeparatedDraw r w
  let G := E.filter drawTest
  let B := D.filter fun w => ¬drawTest w
  let raw := univ.filter (fun q : Shape (d+1) M => SeedGeometry r h q ∧ shapeTest q)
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
