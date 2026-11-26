import Round4.CataloguePruning
import Mathlib.Data.Fintype.BigOperators

namespace Round4.Catalogue
open Finset
variable {C : Type*} [Fintype C] [DecidableEq C] {B : Nat}

/-- All shapes in one cell read the same draw. Unused symbols implement
the thinning of a uniform prescription to marginal 1/B. -/
def selectedDraws (c : C) (a : Fin B) : Finset (C → Fin B) :=
  univ.filter fun w => w c = a

private theorem slice_mass (s : C → Finset (Fin B)) (c : C) (a : Fin B) (ha : a ∈ s c) :
    (s c).card * ((Fintype.piFinset s).filter (fun w => w c = a)).card = (Fintype.piFinset s).card := by
  rw [Fintype.card_filter_piFinset_eq_of_mem _ _ ha,Fintype.card_piFinset]
  exact mul_prod_erase univ (fun j => (s j).card) (mem_univ c)

theorem selection_mass (c : C) (a : Fin B) :
    B*(selectedDraws c a).card = Fintype.card (C → Fin B) := by
  simpa [selectedDraws] using slice_mass (fun _ => univ) c a (mem_univ _)

theorem joint_selection_mass {c v : C} (distinct : c ≠ v) (a b : Fin B) :
    B^2 * ((selectedDraws c a) ∩ (selectedDraws v b)).card = Fintype.card (C → Fin B) := by
  let s : C → Finset (Fin B) := Function.update (fun _ => univ) c {a}
  have first : Fintype.piFinset s = selectedDraws c a := by
    simpa [s,selectedDraws] using Fintype.piFinset_update_singleton_eq_filter_piFinset_eq
      (fun _ : C => (univ : Finset (Fin B))) c (mem_univ a)
  have sv : s v = univ := Function.update_of_ne distinct.symm ..
  have h := slice_mass s v b (sv ▸ mem_univ b)
  have ei : (Fintype.piFinset s).filter (fun w => w v = b) = (selectedDraws c a) ∩ (selectedDraws v b) := by
    rw [first]; ext w; simp [selectedDraws]
  rw [ei,first,sv,card_univ,Fintype.card_fin] at h
  rw [pow_two,Nat.mul_assoc,h,selection_mass]

/-- A finite family of actual draws with exact cell marginals and edge-pair
marginals, supplied directly to the pruning theorem. -/
theorem sample_and_prune {V : Type*} [DecidableEq V] (raw : Finset V) (r : Nat) (hr : 0 < r)
    (tag : V → C) (prescription : V → Fin (72*r^2)) (out : V → Finset V)
    (degree : ∀ q ∈ raw, (out q).card ≤ 12*r^2)
    (cross : ∀ q ∈ raw, ∀ v ∈ out q, tag q ≠ tag v) :
    ∃ catalogues : (C → Fin (72*r^2)) → Finset V,
      (∀ w, catalogues w ⊆ raw ∧ (∀ q ∈ catalogues w, w (tag q) = prescription q) ∧
        ∀ q ∈ catalogues w, ∀ v ∈ out q, v ∉ catalogues w) ∧
      raw.card * Fintype.card (C → Fin (72*r^2)) ≤ 87*r^2 * ∑ w, (catalogues w).card ∧
      ∃ w, raw.card ≤ 87*r^2*(catalogues w).card := by
  let draw (v : V) := selectedDraws (tag v) (prescription v)
  have nonempty : (univ : Finset (C → Fin (72*r^2))).Nonempty :=
    ⟨fun _ => ⟨0,by positivity⟩,mem_univ _⟩
  obtain ⟨cats,keep,avg,one⟩ := prune_catalogue raw univ nonempty draw out r hr
    (fun _ _ => subset_univ _) degree
    (fun q _ => by simpa [draw] using selection_mass (tag q) (prescription q))
    (fun q hq v hv => by simpa [draw] using
      (joint_selection_mass (cross q hq v hv) (prescription q) (prescription v)).le)
  refine ⟨cats,fun w => ?_,by simpa using avg,by simpa using one⟩
  obtain ⟨subset,selected,safe⟩ := keep w
  exact ⟨subset,fun q hq => (mem_filter.mp (selected q hq)).2,safe⟩

end Round4.Catalogue
