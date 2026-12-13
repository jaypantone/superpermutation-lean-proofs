import Triad.AnchorColors

namespace Barrier.Lap
noncomputable section
open Hooks Finset
open scoped Classical

def rest (x : U) := (univ.erase x).erase (anchor x)

theorem rest_iff {x z : U} : z∈rest x ↔ z≠anchor x ∧ z≠x := by simp [rest]

def order (x : U) : Index ≃ ↥(rest x) := Fintype.equivOfCardEq (by
  rw [Fintype.card_coe,rest,card_erase_of_mem (by simp [(different x).symm]),
    card_erase_of_mem (mem_univ _),card_univ,sixteen,Fintype.card_fin])

def label (x : U) (i : Index) := (order x i).val

theorem label_rest (x : U) (i : Index) : label x i≠anchor x ∧ label x i≠x :=
  rest_iff.mp (order x i).property

theorem label_one (x : U) : Function.Injective (label x) :=
  fun _ _ e => (order x).injective (Subtype.ext e)

theorem label_full (x z : U) (a : z≠anchor x) (n : z≠x) :
    ∃ i, label x i=z := by
  obtain ⟨i,e⟩ := (order x).surjective ⟨z,rest_iff.mpr ⟨a,n⟩⟩
  exact ⟨i,congrArg Subtype.val e⟩

variable {x : U} {f : Residue} {b : ℕ} {v : Blocks b}

def pos (x : U) (f : Residue) (v : Blocks b) (i : Index) :=
  4*(v i).val + ((shade (f (label x i))+4-origin x f)%4)

theorem index (x : U) (f : Residue) (v : Blocks b) (i : Index) :
    pos x f v i/4=(v i).val := by unfold pos;omega

theorem color (x : U) (f : Residue) (v : Blocks b) (i : Index) :
    f (label x i)=dye (origin x f + pos x f v i) := by
  refine (shade_dye _).symm.trans (dye_iff.mpr ?_)
  unfold pos origin
  have := shade_bound (f (anchor x))
  omega

theorem margin (x : U) (f : Residue) (h : v∈sites b) (i : Index) :
    5≤pos x f v i ∧ pos x f v i+5+28≤4*b := by
  have := room h i
  unfold pos
  omega

theorem distance (h : v∈sites b) {i j : Index} (ne : i≠j)
    (e : pos x f v i≤pos x f v j) : pos x f v i+5≤pos x f v j := by
  have g := far h ne
  unfold close at g
  unfold pos at e ⊢
  omega

theorem sorted (x : U) (f : Residue) (h : v∈sites b) :
    ∃ I : List Index, I.length=14 ∧ (∀ i, i∈I) ∧
      I.Pairwise (fun i j => pos x f v i+5≤pos x f v j) := by
  let L := (univ (α:=Index)).toList
  let cmp := fun i j => decide (pos x f v i ≤ pos x f v j)
  have e := List.mergeSort_perm L cmp
  have g := List.pairwise_mergeSort (le:=cmp) (by simp only [cmp,decide_eq_true_eq];omega)
    (by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq];omega) L
  have t : (L.mergeSort cmp).Nodup := e.nodup_iff.mpr (nodup_toList _)
  refine ⟨_,by rw [e.length_eq];simp [L,Index],fun i => e.mem_iff.mpr (by simp [L]),?_⟩
  exact (t.and g).imp (fun r => distance h r.1 (of_decide_eq_true r.2))

end
end Barrier.Lap

