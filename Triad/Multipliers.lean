import Triad.Grow
import Mathlib.Data.Nat.Factorial.Basic

/-! Exact factorial factors for transported row and contour counts. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound Nat
variable {α : Type} {a xs ys : List α} {s y : α} {rs : Rows α} {j m : ℕ}

theorem factorial_ext (m : ℕ) (l : 1≤m) (n : ℕ) :
    (m-1).factorial*Ext.ext m n=(m+n-1).factorial := by
  induction n with
  | zero => simp [Ext.ext]
  | succ n ih =>
    rw [Ext.ext,← Nat.mul_assoc,ih,show m+(n+1)-1=m+n by omega]
    conv => rhs; rw [show m+n=m+n-1+1 by omega,Nat.factorial_succ]
    rw [show m+n-1+1=m+n by omega,Nat.mul_comm]

theorem ratio (m : ℕ) (l : 1≤m) (n : ℕ) :
    (m-1).factorial*Ext.ext m n=(n+m-1).factorial := by
  rw [factorial_ext _ l,Nat.add_comm m]

namespace Fresh
variable (p : Fresh a s xs)
include p

theorem amount (b : BasedOn a s rs) :
    (a.length-1).factorial*(grow xs rs).length=rs.length*((xs++a).length-1).factorial := by
  have := p.enough
  rw [(p.mult b).1,← Nat.mul_assoc,ratio _ (by omega),List.length_append,Nat.mul_comm]

theorem cost (b : BasedOn a s rs) :
    (a.length-1).factorial*tax (grow xs rs)=tax rs*((xs++a).length-1).factorial := by
  have := p.enough
  rw [(p.mult b).2,← Nat.mul_assoc,ratio _ (by omega),List.length_append,Nat.mul_comm]

theorem groups (b : BasedOn a s rs) (c : Closed rs j) :
    Closed (grow xs rs) (j*Ext.ext (a.length-1) xs.length) := by
  induction xs with
  | nil => simpa [grow,Ext.ext] using c
  | cons x ys ih =>
    have ok := ih p.rest
    have z := ok.lift x p.rest.size (normal (p.rest.base b))
    have := p.enough
    rw [List.length_append,show ys.length+a.length-1=a.length-1+ys.length by omega,
      Nat.mul_assoc] at z
    rw [grow,List.length_cons,Ext.ext]
    exact z

theorem contours (b : BasedOn a s rs) (c : Closed rs j) :
    ∃ J, Closed (grow xs rs) J ∧ (a.length-2).factorial*J=j*((xs++a).length-2).factorial := by
  refine ⟨_,p.groups b c,?_⟩
  have := p.enough
  rw [Nat.mul_left_comm,(show a.length-2=a.length-1-1 by omega),ratio _ (by omega),
    List.length_append,show xs.length+(a.length-1)-1=xs.length+a.length-2 by omega]

end Fresh
end Barrier.Assemble

