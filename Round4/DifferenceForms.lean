import Round4.TruncatedDraws

namespace Round4.Catalogue
open Finset

/-- Labels are anchored at zero, with every ordinary label (including the
dependent site) in its own successor slot. -/
def labelledSite {M d : Nat} (w : Fin d → ZMod M) : Fin (d+2) → ZMod M :=
  Fin.cons 0 (completeSample w)

def diffCoeff {N : Nat} (a b c e t : Fin N) : ℤ :=
  (if t=a then 1 else 0) - (if t=b then 1 else 0) -
  (if t=c then 1 else 0) + (if t=e then 1 else 0)

def freeCoeff {d : Nat} (a b c e : Fin (d+2)) (i : Fin d) : ℤ :=
  diffCoeff a b c e i.castSucc.succ - diffCoeff a b c e (Fin.last d).succ

def NontrivialDiff {N : Nat} (a b c e : Fin N) : Prop :=
  ¬((a=b ∧ c=e) ∨ (a=c ∧ b=e))

private theorem coeff_abs {d : Nat} (a b c e t : Fin d) : |diffCoeff a b c e t| ≤ 2 := by
  simp only [diffCoeff,abs_le]
  split_ifs <;> decide

theorem free_coeff_abs {d : Nat} (a b c e : Fin (d+2)) (i : Fin d) :
    |freeCoeff a b c e i| ≤ 4 := by
  exact (abs_sub ..).trans (add_le_add (coeff_abs ..) (coeff_abs ..))

/-- An unused ordinary label forces any constant ordinary coefficient to
vanish. The sum of coefficients then fixes the anchored coefficient too. -/
theorem exists_free_coeff {d : Nat} (hd : 4≤d) {a b c e : Fin (d+2)} (nontriv : NontrivialDiff a b c e) :
    ∃ i, freeCoeff a b c e i ≠ 0 := by
  classical
  by_contra! no
  let z : Fin (d+2) := 0
  let used : Finset (Fin (d+2)) := {z,a,b,c,e}
  have small : used.card ≤ 5 := by
    dsimp [used]
    have := card_insert_le z ({a,b,c,e} : Finset _); have := card_insert_le a ({b,c,e} : Finset _)
    have := card_insert_le b ({c,e} : Finset _); have := card_insert_le c ({e} : Finset _)
    simp only [card_singleton] at *; omega
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (s := used) (t := univ)
    (by rw [card_univ,Fintype.card_fin]; omega)
  simp only [used,mem_insert,mem_singleton,not_or] at hu
  have equal (i : Fin (d+1)) : diffCoeff a b c e i.succ = diffCoeff a b c e (Fin.last d).succ := by
    exact Fin.lastCases rfl (fun j => sub_eq_zero.mp (no j)) i
  obtain ⟨i,ui⟩ := Fin.exists_succ_eq_of_ne_zero hu.1
  have dc : diffCoeff a b c e (Fin.last d).succ=0 := by
    rw [← equal i,ui]; simp [diffCoeff,hu]
  have zero (j : Fin (d+1)) : diffCoeff a b c e j.succ=0 := (equal j).trans dc
  have total : ∑ j, diffCoeff a b c e j=0 := by
    simp [diffCoeff,sum_add_distrib,sum_sub_distrib]
  rw [Fin.sum_univ_succ] at total
  have all (j) : diffCoeff a b c e j=0 :=
    Fin.cases (by simpa [zero] using total) zero j
  have l := all a; have m := all b; have n := all c; have p := all e
  apply nontriv
  simp only [diffCoeff,ite_true] at l m n p
  by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases ae : a=e <;>
    by_cases bc : b=c <;> by_cases be : b=e <;> by_cases ce : c=e <;> simp_all

/-- Substitution of the dependent negative sum gives the exact linear
form on the iid coordinates, also for comparisons involving the anchor. -/
theorem labelled_difference {M d : Nat} (w : Fin d → ZMod M) (a b c e : Fin (d+2)) :
    labelledSite w a-labelledSite w b-(labelledSite w c-labelledSite w e) =
      ∑ i, (freeCoeff a b c e i : ZMod M)*w i := by
  let C := diffCoeff a b c e
  let x := labelledSite w
  have full : ∑ j, (C j : ZMod M)*x j = x a-x b-(x c-x e) := by
    simp only [C,diffCoeff,Int.cast_add,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,
      add_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_sub_distrib]
    simp; abel
  change x a-x b-(x c-x e)=_
  rw [← full,Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  simp only [x,labelledSite,Fin.cons_zero,Fin.cons_succ,completeSample,Fin.lastCases_castSucc,
    Fin.lastCases_last,mul_zero,zero_add,mul_neg,mul_sum,freeCoeff,Int.cast_sub,sub_mul,sum_sub_distrib,C]
  abel

end Round4.Catalogue
