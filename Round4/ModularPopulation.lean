import Round4.DifferenceForms
import Round4.LinearAtoms
import Round4.GeometryPopulation

namespace Round4.Catalogue
open Finset
variable {M d : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def DifferenceHit (t : Nat) (w : Fin d → ZMod M) : Prop :=
  let x := labelledSite w
  ∃ a b c e, NontrivialDiff a b c e ∧ x a-x b-(x c-x e) ∈ signedBox M t

def ScaledHit (t : Nat) (u : ZMod M) (w : Fin d → ZMod M) : Prop :=
  let x := labelledSite w
  ∃ a b, a≠b ∧ u*(x a-x b) ∈ signedBox M t

private theorem one_comparison {J t : Nat} (d : Nat) (hd : 4≤d+1) (hJ : J≤M)
    (u : ZMod M) (hu : IsUnit u) (a b c e : Fin (d+1+2)) :
    ((truncatedDraws M J (d+1)).filter fun w => NontrivialDiff a b c e ∧
      u*(labelledSite w a-labelledSite w b-(labelledSite w c-labelledSite w e)) ∈ signedBox M t).card ≤
      4*(2*t+1)*J^d := by
  by_cases nontriv : NontrivialDiff a b c e
  · obtain ⟨i,ne⟩ := exists_free_coeff hd nontriv
    have cap := linear_atom_loss J hJ (freeCoeff a b c e) i ne u hu (signedBox M t)
    have abs : (freeCoeff a b c e i).natAbs ≤ 4 := by
      have v := free_coeff_abs a b c e i; rw [← Int.natCast_natAbs] at v; exact_mod_cast v
    simp only [nontriv,true_and,labelled_difference] 
    exact cap.trans (by gcongr; exact signedBox_card t)
  · simp [nontriv]

/-- Union over all four indexed slots. Comparisons to zero are included
by taking a diagonal pair; comparisons identically zero are omitted. -/
theorem indexed_difference_loss (J t : Nat) (hd : 4≤d+1) (hJ : J≤M) :
    ((truncatedDraws M J (d+1)).filter (DifferenceHit t)).card ≤
      (d+3)^4 * (4*(2*t+1))*J^d := by
  classical
  let N := Fin (d+3)
  let E (v : N × N × N × N) := (truncatedDraws M J (d+1)).filter fun w =>
    let (a,b,c,e) := v
    NontrivialDiff a b c e ∧
      (1:ZMod M)*(labelledSite w a-labelledSite w b-(labelledSite w c-labelledSite w e)) ∈ signedBox M t
  have cover : ((truncatedDraws M J (d+1)).filter (DifferenceHit t)) ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨inD,a,b,c,e,nontriv,test⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨(a,b,c,e),mem_univ _,mem_filter.mpr ⟨inD,nontriv,by simpa using test⟩⟩
  have cap := (card_le_card cover).trans (card_biUnion_le_card_mul univ E _ (fun ⟨a,b,c,e⟩ _ =>
    one_comparison d hd hJ 1 isUnit_one a b c e))
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,N] at cap
  convert cap using 1; ring

/-- A unit scale preserves the four-preimage bound even when the scale is
as large as r−2. Only the two distinct slot indices are enumerated. -/
theorem scaled_difference_loss (J t : Nat) (hd : 4≤d+1) (hJ : J≤M) (u : ZMod M) (hu : IsUnit u) :
    ((truncatedDraws M J (d+1)).filter (ScaledHit t u)).card ≤
      (d+3)^2 * (4*(2*t+1))*J^d := by
  classical
  let N := Fin (d+3)
  let E (v : N × N) := (truncatedDraws M J (d+1)).filter fun w =>
    v.1 ≠ v.2 ∧ u*(labelledSite w v.1-labelledSite w v.2) ∈ signedBox M t
  have cover : ((truncatedDraws M J (d+1)).filter (ScaledHit t u)) ⊆ univ.biUnion E := by
    intro w hw; obtain ⟨inD,a,b,ne,test⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨inD,ne,test⟩⟩
  have each (i : N × N) (_ : i∈univ) : (E i).card ≤ 4*(2*t+1)*J^d := by
    have ct := one_comparison (t := t) d hd hJ u hu i.1 i.2 0 0
    have eq : NontrivialDiff i.1 i.2 0 0 ↔ i.1 ≠ i.2 := by
      unfold NontrivialDiff; constructor
      · intro h eq; exact h (Or.inl ⟨eq,rfl⟩)
      · rintro h (⟨eq,_⟩|⟨a,b⟩); exact h eq; exact h (a.trans b.symm)
    simpa [E,eq] using ct
  have cap := (card_le_card cover).trans (card_biUnion_le_card_mul univ E _ each)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,N] at cap
  convert cap using 1; ring

end Round4.Catalogue
