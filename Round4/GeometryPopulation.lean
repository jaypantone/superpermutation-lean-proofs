import Round4.PopulationLosses

namespace Round4.Catalogue
open Finset
variable {M d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def Preliminary (r h J : Nat) (w : Fin d → ZMod M) : Prop :=
  DepFits J w ∧ TerminalHit J h w ∧ LineMesh J (h-30*r) w ∧ WithinBins r w ∧ ¬RawPairEvent r h J w

/-- More than 61 percent of all truncated draws pass the five joint
geometry tests. The discrepancy and indexed separation tests can still
be imposed by subtracting their own unconditional losses. -/
theorem preliminary_population (s : SampleScale r M d h J) (div : r ∣ M) :
    let D := truncatedDraws M J d
    0.61*(J:ℝ)^d ≤ ((D.filter (Preliminary r h J)).card:ℝ) := by
  classical
  let D := truncatedDraws M J d
  let G := D.filter (Preliminary r h J)
  let A := D.filter fun w => ¬DepFits J w
  let B := D.filter fun w => ¬TerminalHit J h w
  let C := D.filter fun w => ¬LineMesh J (h-30*r) w
  let E := D.filter fun w => ¬WithinBins r w
  let F := D.filter (RawPairEvent r h J)
  obtain ⟨ha,hb,hc,he,hf⟩ := population_losses s div
  change (A.card:ℝ)≤_ at ha
  change (B.card:ℝ)≤_ at hb
  change (C.card:ℝ)≤_ at hc
  change (E.card:ℝ)≤_ at he
  change (F.card:ℝ)≤_ at hf
  have cover : D ⊆ ((((G∪A)∪B)∪C)∪E)∪F := by
    intro w hw; simp only [G,A,B,C,E,F,mem_union,mem_filter,hw,true_and,Preliminary]; tauto
  have size : D.card ≤ G.card+A.card+B.card+C.card+E.card+F.card := by
    have := card_le_card cover
    have := card_union_le G A; have := card_union_le (G∪A) B
    have := card_union_le ((G∪A)∪B) C; have := card_union_le (((G∪A)∪B)∪C) E
    have := card_union_le ((((G∪A)∪B)∪C)∪E) F
    omega
  rw [show D.card=J^d from truncated_draws_card J (s.cutoff ▸ Nat.sub_le ..)] at size
  have bound := (Nat.cast_le (α := ℝ)).mpr size; push_cast at bound
  change 0.61*(J:ℝ)^d ≤ (G.card:ℝ)
  linarith [show 0≤(J:ℝ)^d by positivity]

/-- Actual sorted shapes coming from injective marked presentations
inherit the full wrap range, ordinary gap caps, bin interiors and absence
of exceptional indices. -/
theorem preliminary_sorted {w : Fin d → ZMod M} {q : Shape (d+1) M} {π}
    (s : SampleScale r M d h J) (inDraws : w ∈ truncatedDraws M J d)
    (good : Preliminary r h J w) (inj : Function.Injective (completeSample w))
    (sorted : StrictMono q) (spells : Spells w q π) :
    h ≤ M-(q (Fin.last (d+1))).val ∧ M-(q (Fin.last (d+1))).val ≤ 2*h ∧
    (∀ i : Fin (d+1), (q i.succ).val-(q i.castSucc).val ≤ h-30*r) ∧
    (∀ i : Fin (d+1), let v := (q i.succ).val
       4*r < v%(1000000*r^2) ∧ v%(1000000*r^2)+4*r < 1000000*r^2 ∧ v+4*r<M) ∧
    ¬Exceptional h q := by
  obtain ⟨dep,near,mesh,bins,clean⟩ := good
  have hJ : J≤M := s.cutoff ▸ Nat.sub_le ..
  have all (i : Fin (d+1)) : completeSample w i ∈ truncatedSites M J := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [completeSample,DepFits] using dep
    · simpa [completeSample] using Fintype.mem_piFinset.mp inDraws j
  have completeSet : ordinarySites (completeSample w) = ordinarySet q := by
    ext x
    simp only [ordinarySites,ordinarySet,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,e⟩ => ⟨π i,(spells i).trans e⟩,fun ⟨j,e⟩ => ⟨π.symm j,by
      rw [← spells,π.apply_symm_apply]; exact e⟩⟩
  have labels := s.labels
  obtain ⟨lower,upper,gaps⟩ := sorted_gaps_of_mesh spells sorted s.cutoff
    (fun i => (mem_truncated hJ _).mp (all i)) near mesh
  refine ⟨lower,upper,gaps,?_,?_⟩
  · intro i; obtain ⟨j,rfl⟩ := π.surjective i
    have eq := congrArg ZMod.val (spells j); rw [ZMod.val_natCast_of_lt (q _).isLt] at eq
    simpa only [eq] using bins j
  · intro bad
    have witness := pair_of_exception q sorted (fun i => (gaps i).trans (Nat.sub_le ..)) bad
    rw [show d+1+2=r by omega,← completeSet] at witness
    apply clean
    refine ⟨inj,?_,witness⟩
    exact image_subset_iff.mpr fun i _ => all i

end Round4.Catalogue
