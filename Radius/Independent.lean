import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace Radius
open Finset
variable {n r m C P : ℕ}
attribute [local instance 10] Classical.propDecidable

/-- Given independent uniform draws, enforce a small menu on distinct
coordinates. Each draw includes an unrestricted coordinate as well. -/
theorem independent_choices {B Θ V : Type} [DecidableEq B] [DecidableEq V] [Fintype B] [Fintype Θ] [Fintype V]
    (inc : Fin n ↪ B) (menu : Fin n → Finset V) (bound : ∀ i, (menu i).card ≤ C) :
    (Fintype.card V)^n * ((univ : Finset (B → Θ × V)).filter
      (fun draw => ∀ i, (draw (inc i)).2 ∈ menu i)).card ≤ C^n*Fintype.card (B → Θ × V) := by
  classical
  let N := Set.range inc
  let index : Fin n ⊕ (Nᶜ : Set B) ≃ B :=
    (Equiv.sumCongr (Equiv.ofInjective inc inc.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl N)
  let e := (Equiv.arrowCongr index.symm (Equiv.refl (Θ × V))).trans (Equiv.sumArrowEquivProdArrow ..)
  let good := (univ : Finset (B → Θ × V)).filter (fun draw => ∀ i, (draw (inc i)).2 ∈ menu i)
  let I (i : Fin n) := (univ : Finset Θ) ×ˢ menu i
  have sub : good.map e.toEmbedding ⊆ (Fintype.piFinset I) ×ˢ univ := by
    intro v hv
    obtain ⟨draw,hd,rfl⟩ := mem_map.mp hv
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
      mem_product.mpr ⟨mem_univ _,(mem_filter.mp hd).2 i⟩),mem_univ _⟩
  have size := card_le_card sub
  rw [card_map,card_product,card_univ,Fintype.card_piFinset] at size
  have small : ∏ i, (I i).card ≤ (Fintype.card Θ*C)^n := calc
    _ ≤ ∏ _i : Fin n, Fintype.card Θ*C := Finset.prod_le_prod (fun i _ => by
      rw [show (I i).card=Fintype.card Θ*(menu i).card by simp [I]]
      exact Nat.mul_le_mul_left _ (bound i))
    _ = _ := by simp
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
  apply (Nat.mul_le_mul_left _ (size.trans (Nat.mul_le_mul_right _ small))).trans
  rw [mul_pow,mul_pow]; exact le_of_eq (by ring)

theorem integrated {B Θ V U : Type} [DecidableEq B] [DecidableEq V] [Fintype B] [Fintype Θ] [Fintype V] [Fintype U]
    (inc : Fin n ↪ B) (ok : U → Prop) [DecidablePred ok]
    (menu : U → Fin n → Finset V) (bound : ∀ u i, (menu u i).card ≤ C)
    (rp : 0 < Fintype.card V)
    (mass : m^n*(univ.filter ok).card ≤ (P*Fintype.card V)^n*Fintype.card U) :
    let G := B → Θ × V
    m^n*((univ : Finset (U × G)).filter fun w => ok w.1 ∧
      ∀ i, (w.2 (inc i)).2 ∈ menu w.1 i).card ≤ (P*C)^n*Fintype.card (U × G) := by
  classical
  intro G
  let F (u) := (univ : Finset G).filter (fun draw => ∀ i, (draw (inc i)).2 ∈ menu u i)
  let A := univ.filter ok
  have each (u) : (Fintype.card V)^n*(F u).card ≤ C^n*Fintype.card G :=
    independent_choices inc (menu u) (bound u)
  have size : ((univ : Finset (U × G)).filter fun w => ok w.1 ∧
      ∀ i, (w.2 (inc i)).2 ∈ menu w.1 i).card = ∑ u∈A, (F u).card := by
    simp only [card_filter,Fintype.sum_prod_type,A,sum_filter,F]
    apply sum_congr rfl; intro u _; by_cases h : ok u <;> simp [h]
  rw [size,Fintype.card_prod]
  apply (Nat.mul_le_mul_left_iff (pow_pos rp n)).mp
  have bound' : (Fintype.card V)^n*(∑ u∈A, (F u).card) ≤ A.card*(C^n*Fintype.card G) := by
    rw [mul_sum]
    simpa using sum_le_sum (s := A) (fun i _ => each i)
  calc
    _ = m^n*((Fintype.card V)^n*(∑ u∈A, (F u).card)) := by ring
    _ ≤ m^n*(A.card*(C^n*Fintype.card G)) := Nat.mul_le_mul_left _ bound'
    _ = (m^n*A.card)*(C^n*Fintype.card G) := by ring
    _ ≤ ((P*Fintype.card V)^n*Fintype.card U)*(C^n*Fintype.card G) := Nat.mul_le_mul_right _ mass
    _ = _ := by rw [mul_pow,mul_pow]; ring

end Radius
