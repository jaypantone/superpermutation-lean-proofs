import Triad.FifthFactorial

/-! Concrete bounds on the precision parameters. The initial size
is exponential in D and the length of a matcher is exponential in
that initial size. -/
namespace Barrier.Effective
noncomputable section
open Finset Filter Triad Sampling Lift Lift.Growth Lift.Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

variable {k n j t D R S L Z T : ℕ} {q : ℝ}

theorem explicit_accuracy (D : ℕ) :
    ∃ L t, Accuracy (3^(D+10)) L t D ∧ L≤3^(3^(D+10)) := by
  let u := 3^(D+1)
  let m := 120*u+1
  let t := 3*2^m
  let L := 6*t*u
  let S := 3^(D+10)
  have e : S=u*19683 := by
    unfold S u
    rw [show D+10=D+1+9 by omega,pow_add 3 (D+1) 9]
    rfl
  have p : 3≤u := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have a : u≤3^u := (Nat.lt_pow_self (by decide)).le
  have b : t≤3^(120*u+2) := by
    rw [show 120*u+2=m+1 by unfold m;omega,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have c : L≤3^(121*u+4) := by
    calc
      _ ≤ 3^2*3^(120*u+2)*3^u :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) b) a
      _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  have f : 3≤t := Nat.le_mul_of_pos_right _ (by positivity : 0<2^m)
  have g : 361≤2^m := by
    have v : m<2^m := Nat.lt_pow_self (by decide)
    unfold m at *
    omega
  have l : 100≤L := by
    unfold L
    have h : 100≤6*t := by unfold t;omega
    exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨L,t,⟨by change 10100≤S;omega,by omega,b.trans (Nat.pow_le_pow_right (by decide)
    (by change 120*u+2≤S;omega)),l,le_rfl,?_,?_⟩,
    c.trans (Nat.pow_le_pow_right (by decide) (by change 121*u+4≤S;omega))⟩
  · calc
      _ ≤ 3*(3*3^(121*u+4))^2*3^(120*u+2)*3^u := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (by decide)
          (Nat.pow_le_pow_left (Nat.mul_le_mul (by decide) c) _)) b) a
      _ = 3^(1+(1+(121*u+4))*2+(120*u+2)+u) := by
        rw [pow_add _ _ u,pow_add _ _ (120*u+2),pow_add _ 1, pow_mul,
          pow_add _ 1,pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change _≤2*S;omega)
  intro x
  have b' := Triad.failure_bound t m le_rfl x
  change (missed t x).card*u≤_
  unfold m at b'
  nlinarith only [b',Nat.zero_le (missed t x).card]
end
end Barrier.Effective

