import Crest.Occupancy
import Round4.SectionOne

/-! Average over the guard distribution before choosing the catalogue.
Only a small fraction of shapes have a bad conditional probability. -/
namespace Crest
open Finset Round4.Catalogue
variable {d r M : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

theorem conditional_limit {X Y : Type} [Fintype Y] (A : Finset X)
    (P : X → Y → Prop) (k t : ℕ)
    (limit : ∀ y, k*t*(A.filter fun q => ¬P q y).card ≤ A.card)
    (B : Finset X) (inc : B⊆A)
    (high : ∀ q∈B, ¬(t*(univ.filter fun y => ¬P q y).card ≤ Fintype.card Y)) :
    k*B.card ≤ A.card := by
  let f (q : X) := (univ.filter fun y => ¬P q y).card
  by_cases hp : 0<Fintype.card Y
  · apply (Nat.mul_le_mul_right_iff hp).mp
    have hq (q) (hq : q∈B) : Fintype.card Y ≤ t*f q :=
      (lt_of_not_ge (high q hq)).le
    have swap : ∑ q∈A, f q = ∑ y, (A.filter fun q => ¬P q y).card := by
      simp only [f,card_filter]; exact sum_comm
    calc
      _ = k*(∑ _q∈B, Fintype.card Y) := by simp [mul_assoc]
      _ ≤ k*(∑ q∈B, t*f q) := Nat.mul_le_mul_left _ (sum_le_sum hq)
      _ ≤ k*(∑ q∈A, t*f q) := Nat.mul_le_mul_left _ (sum_le_sum_of_subset inc)
      _ = ∑ y, k*t*(A.filter fun q => ¬P q y).card := by
        rw [←mul_sum,swap,←mul_sum,←mul_assoc]
      _ ≤ ∑ _y : Y, A.card := sum_le_sum fun y _ => limit y
      _ = _ := by simp [mul_comm]
  · have zero : B=∅ := by
      apply eq_empty_of_forall_notMem; intro q hq
      have h := card_le_univ (univ.filter fun y => ¬P q y)
      apply high q hq
      rw [show (univ.filter fun y => ¬P q y).card=0 by omega,mul_zero]
      exact Nat.zero_le _
    change k*B.card ≤ A.card
    simp [zero]

def Good (r : ℕ) (q : Shape (d+1) M) := Reliable r q ∧ Mild r q

set_option maxHeartbeats 1200000 in
theorem prune (hr : 4096≤r) (dr : d+3=r) (short : M≤r^4)
    (stage : 2^120*r^3≤M) (unit : IsUnit ((d+1:ℕ):ZMod M))
    (A : Finset (Shape (d+1) M)) (order : ∀ q∈A, StrictMono q ∧ q 0=0)
    (full : M^d ≤ 112 * (d+1).factorial * A.card) :
    M^d ≤ 224 * (d+1).factorial * (A.filter (Good r)).card := by
  let B := A.filter fun q => ¬Reliable r q
  let C (a : ZMod M) := A.filter fun q => ¬Full r q a
  let u := -((d+1:ℕ):ZMod M)
  have rp : 0<r := by omega
  have one : 6*B.card ≤ A.card := by
    have b : r^14 * B.card ≤ A.card := by
      have every (y : SitesDraw (d+2) M) :
          r^14*r^6*(A.filter fun q => ¬Steady r q (positions y)).card ≤ A.card := by
        rw [←pow_add]
        exact few_steady_failures hr dr short A order full y
      exact conditional_limit (Y:=SitesDraw (d+2) M) A
        (fun q y => Steady r q (positions y)) (r^14) (r^6) every B (filter_subset ..) (fun q hq => (mem_filter.mp hq).2)
    exact le_trans (Nat.mul_le_mul_right _ ((show 6≤r by omega).trans
      (by simpa using Nat.pow_le_pow_right rp (show 1≤14 by decide)))) b
  have next (a : ZMod M) (ha : IsUnit a) : 6*(C a).card ≤ A.card := by
    apply le_trans _ (few_full_failures hr dr short stage A order full a ha)
    exact Nat.mul_le_mul_right _ ((show 6≤r by omega).trans
      (by simpa using Nat.pow_le_pow_right rp (show 1≤20 by decide)))
  have two := next 1 isUnit_one
  have three := next u unit.neg
  have cover : A ⊆ ((A.filter (Good r) ∪ B) ∪ C 1) ∪ C u := by
    intro q hq
    simp only [mem_union,mem_filter,Good,Mild,B,C,hq,true_and,u]
    tauto
  have small : A.card ≤ 2 * (A.filter (Good r)).card := by
    have c := card_le_card cover
    have e := card_union_le (A.filter (Good r)) B
    have f := card_union_le (A.filter (Good r) ∪ B) (C 1)
    have g := card_union_le ((A.filter (Good r) ∪ B) ∪ C 1) (C u)
    omega
  exact full.trans ((Nat.mul_le_mul_left _ small).trans_eq (by ring))
end Crest
