import Crest.Orbit
import Crest.Static

/-! The alternating statistic has one origin computed before the
translation and the sweep are chosen. -/
namespace Crest
open Finset Radius Round4.Catalogue
variable {M k d r T : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def base (y : Fin k → Fin M) (i : Fin k) :=
  (y i).val-((univ.image y).filter (· <y i)).card

noncomputable def background (y : Fin k → Fin M) : ℤ :=
  ∑ i, (-1:ℤ)^rank y i * base y i

noncomputable def center (y : Fin (d+2) → Fin M) (q : Shape (d+1) M) :=
  background y + layer y (placed q 0)

noncomputable def missing (y : Fin k → Fin M) (z : Fin k → ZMod M) (j : Option (Fin k)) : ℤ :=
  j.elim 0 (fun l => stripe y (z l))

theorem component (y : Fin k → Fin M) (z : Fin k → ZMod M) (j : Option (Fin k)) :
    (∑ l, if some l≠j then stripe y (z l) else (0:ℤ)) =
      layer y z - missing y z j := by
  cases j with
  | none => simp [layer,missing]
  | some a =>
    simp only [layer,missing,Option.elim_some,ne_eq,Option.some.injEq,ite_not]
    rw [eq_sub_iff_add_eq]
    conv_lhs =>
      rhs
      rw [←show (∑ l, if l=a then stripe y (z l) else 0) = stripe y (z a) by simp]
    rw [←sum_add_distrib]
    apply sum_congr rfl; intro i _; split <;> simp

theorem decompose (r : ℕ) (y : Fin k → Fin M) (z : Fin k → ZMod M) (j : Option (Fin k))
    (order : ord (steadyRank y z j)=rank y) :
    alt r (steadyRank y z j) = ((background y + layer y z - missing y z j:ℤ):ZMod r) := by
  have split : ∑ i, (-1:ℤ)^rank y i * (steadyRank y z j i:ℤ) =
      background y + layer y z - missing y z j := by
    rw [add_sub_assoc,←component]
    simp only [steadyRank,Nat.cast_add,mul_add,sum_add_distrib]
    unfold background base
    congr 1
    simp only [card_filter, Nat.cast_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    by_cases use : some l≠j
    · simp [use,stripe,apply_ite,mul_ite]
    · simp [use]
  rw [←split,alt,order]
  push_cast
  rfl

theorem measured (y : Fin (d+2) → Fin M) (q : Shape (d+1) M)
    (inj : Function.Injective y) (ev : Even (d+2)) (limit : Steady r q y)
    (t : ZMod M) (p : Fin (d+2) → Bool) (j : Option (Fin (d+2)))
    (few : (nearPairs T (placed q t) y).card≤10) :
    let z := fun l => ((q l).val:ZMod M)+t+(p l).toNat
    let a := steadyRank y z j
    ord a=ord (fun i => (y i).val) →
    ∀ v : ZMod r, Near 5 (alt r a) v → Near (reach r+28) (center y q:ZMod r) v := by
  intro z a order v close
  have mt : |missing y z j|≤1 := by
    cases j with
    | none => simp [missing]
    | some l => exact stripe_bound y inj (z l)
  have first := abs_le.mp (translation y inj q limit t)
  have second : |layer y z-layer y (placed q t)|≤20 := partial_shift y inj ev _ p few
  rw [abs_le] at mt second
  let D := center y q - (background y+layer y z-missing y z j)
  obtain ⟨w,wt,eq⟩ := close
  have b : |w+D|≤((reach r+28:ℕ):ℤ) := by
    dsimp only [D,center]; rw [abs_le] at wt ⊢; omega
  have stat : (center y q:ZMod r) = alt r a+(D:ZMod r) := by
    rw [decompose r y z j order]; dsimp only [D]; push_cast; ring
  refine ⟨w+D,b,?_⟩
  rcases eq with e|e
  · left; rw [stat,e,Int.cast_add,add_assoc]
  · right; rw [stat,e,Int.cast_add,add_assoc]
end Crest
