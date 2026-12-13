import Triad.BeforeConditioning

/-! Elementary multinomial lower bound at its own mean. No
asymptotic formula for factorials is needed, including at b=0. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Nat
variable {a b g n A i j k : ℕ}

theorem rise (w : i≤j) (v : j≤a) : a^i*j.factorial≤a^j*i.factorial := by
  induction j,w using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [Nat.factorial_succ,pow_succ']
    calc
      _ = (j+1)*(a^i*j.factorial) := by ac_rfl
      _ ≤ a*(a^j*i.factorial) := Nat.mul_le_mul v (ih (by omega))
      _ = _ := by ac_rfl

theorem fall (v : a≤j) : a^j*a.factorial≤a^a*j.factorial := by
  induction j,v using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [Nat.factorial_succ,pow_succ']
    rw [mul_assoc a]
    refine le_trans (Nat.mul_le_mul (show a≤j+1 by omega) ih) ?_
    exact le_of_eq (by ac_rfl)

theorem mode (a i : ℕ) : a^i*a.factorial≤a^a*i.factorial := by
  rcases le_total i a with h|h
  · exact rise h le_rfl
  exact fall h

theorem at_mean (a b n : ℕ) (w : i≤n) :
    a.factorial*b.factorial*(a^i*b^(n-i)*n.choose i)≤n.factorial*a^a*b^b := by
  calc
    _ = n.choose i*((a^i*a.factorial)*(b^(n-i)*b.factorial)) := by ac_rfl
    _ ≤ n.choose i*((a^a*i.factorial)*(b^b*(n-i).factorial)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (mode _ _) (mode _ _))
    _ = _ := by rw [←Nat.choose_mul_factorial_mul_factorial w];ac_rfl

theorem binomial (e : a+b=n) :
    a.factorial*b.factorial*n^n≤(n+1)*(n.factorial*a^a*b^b) := by
  have y := add_pow a b n
  rw [e] at y
  rw [y,mul_sum]
  simp only [Nat.cast_id]
  simpa only [card_range,smul_eq_mul] using
    (sum_le_card_nsmul (range (n+1)) (fun i => a.factorial*b.factorial*(a^i*b^(n-i)*n.choose i))
      (n.factorial*a^a*b^b) (fun _ h => at_mean a b n (Nat.le_of_lt_succ (mem_range.mp h))))

theorem multinomial (e : g+A+b=n) :
    g.factorial*A.factorial*b.factorial*n^n≤(n+1)^2*n.factorial*g^g*A^A*b^b := by
  let c := A+b
  have t := binomial (a:=g) (b:=c) (n:=n) (by unfold c;omega)
  have u : A.factorial*b.factorial*c^c≤(n+1)*(c.factorial*A^A*b^b) :=
    (binomial (a:=A) (b:=b) rfl).trans (Nat.mul_le_mul_right _ (by unfold c;omega : c+1≤n+1))
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos c)
  calc
    _ = (g.factorial*c.factorial*n^n)*(A.factorial*b.factorial) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ t
    _ = ((n+1)*n.factorial*g^g)*(A.factorial*b.factorial*c^c) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ u
    _ = _ := by rw [pow_two];ac_rfl

end
end Barrier.Sampling

