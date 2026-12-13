import Triad.SpacedBlocks

/-! An explicit uniform remainder for the sixteen-letter extension.
The 105 unordered pairs of blocks cost 2100 and the rising factorial
costs 120. The use of m+77 rows rather than m is left as slack. -/
namespace Barrier.Ext

def ext (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => ext m j*(m+j)

theorem lower (m j : ℕ) : m^j ≤ ext m j := by
  induction j with
  | zero => simp [ext]
  | succ j ih => rw [ext,pow_succ]; exact Nat.mul_le_mul ih (Nat.le_add_right _ _)

def triangles : ℕ → ℕ
  | 0 => 0
  | j+1 => triangles j+j

theorem upper (m j : ℕ) : m*ext m j ≤ m*m^j+triangles j*ext m j := by
  induction j with
  | zero => simp [ext]
  | succ j ih =>
    rw [ext,pow_succ,triangles]
    calc
      _ = (m*ext m j)*m + j*(m*ext m j) := by ring
      _ ≤ (m*m^j+triangles j*ext m j)*m + j*(m*ext m j) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = m*(m^j*m)+(triangles j+j)*(ext m j*m) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) _

theorem rate {m b A Z : ℕ} (size : 3 ≤ b) (e : m=4*b) (age : ext m 16=A+Z)
    (good : (safe b).card*4^15*(m+77) ≤ A) :
    m*Z ≤ 2220*ext m 16 := by
  have h : m*m^16 ≤ m*A+2100*ext m 16 := by
    calc
      _ = (m*m^15)*m := by ring
      _ ≤ (m*((safe b).card*4^15)+2100*m^15)*m :=
        Nat.mul_le_mul_right _ (by rw [e]; exact checkpoint_estimate size)
      _ = m*((safe b).card*4^15*m)+2100*m^16 := by ring
      _ ≤ _ := Nat.add_le_add
        (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_add_right m 77)).trans good))
        (Nat.mul_le_mul_left _ (lower _ _))
  have up := upper m 16
  rw [show triangles 16=120 by decide] at up
  have aux : m*ext m 16=m*A+m*Z := by rw [age,Nat.mul_add]
  omega

end Barrier.Ext

