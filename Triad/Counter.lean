import Triad.Carry

/-! Iteration, counter period and detection of spurious chunk changes
by the intermediate copies. -/
namespace Barrier.Clock

def advance (A x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => add A (A^i) (advance A x i)

theorem accumulated {A : ℕ} (pos : 0<A) (x k : ℕ) :
    advance A x k = stage (A^k) x := by
  induction k with
  | zero => rw [advance,Nat.pow_zero,stage_zero]
  | succ k ih => rw [advance,ih,step (Nat.pow_pos pos),Nat.pow_succ]

theorem tick {A x k : ℕ} (pos : 0<A) (lt : x<A^k) :
    advance A x k = (x+1)%(A^k) := by
  rw [accumulated pos,stage,Nat.div_eq_of_lt lt,Nat.mul_zero,Nat.add_zero]

def circuit (A k x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => advance A (circuit A k x i) k

theorem circulate {A k x : ℕ} (pos : 0<A) (lt : x<A^k) (r : ℕ) :
    circuit A k x r = (x+r)%(A^k) := by
  induction r with
  | zero => rw [circuit,Nat.add_zero,Nat.mod_eq_of_lt lt]
  | succ r ih =>
    rw [circuit,ih,tick pos (Nat.mod_lt _ (Nat.pow_pos pos)),Nat.mod_add_mod,Nat.add_assoc]

theorem period {A k x r : ℕ} (pos : 0<A) (lt : x<A^k) (r0 : 0<r)
    (closed : circuit A k x r=x) : A^k ≤ r := by
  rw [circulate pos lt] at closed
  by_contra e
  by_cases l : x+r<A^k
  · rw [Nat.mod_eq_of_lt l] at closed
    omega
  rw [Nat.mod_eq_sub_mod (by omega : A^k ≤ x+r),
    Nat.mod_eq_of_lt (by omega : x+r-A^k < A^k)] at closed
  omega

set_option exponentiation.threshold 4096 in
theorem long_period {β x r n : ℕ} (big : n ≤ 3^(210*β))
    (lt : x < (3^β)^2048) (r0 : 0<r) (closed : circuit (3^β) 2048 x r=x) :
    n^6 ≤ r := by
  have u := period (A:=3^β) (k:=2048) (Nat.pow_pos (by decide)) lt r0 closed
  apply Nat.le_trans _ u
  refine Nat.le_trans (Nat.pow_le_pow_left big 6) ?_
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A carried chunk can be read locally in reverse from the full
counter, including on an arbitrary prescribed post-state. -/
def copyAt (A b x : ℕ) := (chunk A b x,carry b x)
def applyCopy (A b x : ℕ) (p : ℕ × ℕ) := change A b x ((p.1+p.2)%A)

theorem exact_copy {A b x y : ℕ} {p : ℕ × ℕ} (pos : 0<b) (a : 0<A)
    (matchCopy : p=copyAt A b x) (commit : y=applyCopy A b x p) :
    x=sub A b y ∧ p=copyAt A b (sub A b y) := by
  subst p
  change y=add A b x at commit
  rw [commit,undo pos a]
  exact ⟨rfl,rfl⟩

end Barrier.Clock

