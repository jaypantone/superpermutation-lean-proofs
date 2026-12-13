import Triad.RouteEnds
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List

/-! Numerical bounds on the number of pieces and unjoined pieces. -/
namespace Barrier.Paths
noncomputable section
open Finset
open scoped Classical
variable {E X : Type} {s t : E → X} {L : List E} {e : E}

theorem as_sum (s : E → X) (n : (L.map t).Nodup) :
    excess s t L=(L.map fun e => if t e∈L.map s then 0 else 1).sum := by
  let f : X→ℕ := fun x => if x∈L.map s then 0 else 1
  have c : ((L.map t).toFinset \ (L.map s).toFinset).card=∑ x∈(L.map t).toFinset, f x := by
    rw [Finset.sdiff_eq_filter,Finset.card_filter]
    simp only [List.mem_toFinset,ite_not,f]
  rw [excess,c,List.sum_toFinset _ n,List.map_map]
  rfl

def Long (s t : E → X) (k : ℕ) (L : List E) :=
  ∀ u K, K≠[] → (∀ e∈K, e∈L) → Follows s t u K u → k≤K.length

namespace Part
variable {M : List (Part E X)} {P : Part E X} {k : ℕ}

theorem ends_le (h : ∀ p∈M, p.ok s t) (d : M.Pairwise apart)
    (p : (M.flatMap edges).Perm L) (n : (L.map t).Nodup) :
    openCount M≤excess s t L := by
  rw [as_sum s n,← (p.map _).sum_eq,List.map_flatMap,List.flatMap_def,List.sum_flatten,
    List.map_map,openCount]
  apply List.sum_le_sum
  intro P a
  by_cases eq : P.a=P.b
  · simp [loose,eq]
  have z := terminal h d p n a eq
  obtain ⟨y,b,c⟩ := (h _ a).2.last (h _ a).1
  simp only [loose,decide_eq_true eq,Bool.toNat_true,Function.comp_apply]
  apply List.single_le_sum (fun _ _ => Nat.zero_le _)
  exact List.mem_map.mpr ⟨y,b,by simp [c,z]⟩

theorem pieces (h : ∀ p∈M, p.ok s t)
    (p : (M.flatMap edges).Perm L) (z : Long s t k L) :
    k*M.length≤k*openCount M+L.length := by
  have e : k*M.length=(M.map fun _ => k).sum := by
    rw [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.mul_comm]
    rfl
  rw [e,openCount,← List.sum_map_mul_left,← p.length_eq,List.length_flatMap,
    ← List.sum_map_add]
  apply List.sum_le_sum
  intro P a
  by_cases eq : P.a=P.b
  · have g := (h P a).2
    rw [←eq] at g
    exact le_trans (z _ _ (h P a).1
      (fun _ m => p.mem_iff.mp (List.mem_flatMap.mpr ⟨P,a,m⟩)) g) (Nat.le_add_left _ _)
  simp [loose,eq]

end Part
end
end Barrier.Paths

