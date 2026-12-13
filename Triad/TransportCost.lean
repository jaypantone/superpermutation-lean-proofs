import Triad.Pending
import Triad.LiftBill

/-! Factorial accounting down to the last ordinary insertion. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound Nat

variable {α : Type} {a xs ys : List α} {s y : α} {rs vs us ds : Rows α}
  {t : Cost.Totals} {q j A Z : ℕ}

theorem fall {k : ℕ} (h : 2≤k) : (k-1).factorial=(k-1)*(k-2).factorial := by
  conv => lhs; rw [show k-1=k-2+1 by omega,Nat.factorial_succ]
  rw [show k-2+1=k-1 by omega]

theorem Fresh.direct (p : Fresh a s (y::ys)) (b : BasedOn a s rs) (c : Closed rs j) :
    ∃ J, Closed (grow (y::ys) rs) J ∧
      (a.length-1).factorial*J=(a.length-1)*j*((ys++a).length-1).factorial := by
  obtain ⟨J,h,v⟩ := p.contours b c
  have := p.enough
  rw [List.cons_append,List.length_cons,show (ys++a).length+1-2=(ys++a).length-1 by omega] at v
  refine ⟨J,h,?_⟩
  rw [fall (by omega),Nat.mul_assoc,v,Nat.mul_assoc]

theorem Fresh.main (p : Fresh a s (y::ys)) (b : BasedOn a s rs) :
    (a.length-1).factorial*(grow (y::ys) rs).length=rs.length*(ys++a).length.factorial ∧
    (a.length-1).factorial*tax (grow (y::ys) rs)=tax rs*(ys++a).length.factorial := by
  simpa only [List.cons_append,List.length_cons,Nat.add_sub_cancel] using
    And.intro (p.amount b) (p.cost b)

namespace Space
variable (h : Space a xs s q A ds vs us)
include h

theorem ports (p : Fresh (xs++a) s (y::ys)) (len : a.length=2*q) (w : xs.length=16) :
    ∃ J, Closed (grow (y::ys) vs) J ∧
      ((xs++a).length-1).factorial*a.length*(a.length+77)*J=
        30*(ds.length*A)*((ys++(xs++a)).length-1).factorial := by
  obtain ⟨j,c,e⟩ := h.family.transport p (by simp) (by rw [List.length_append,w,len];omega) h.rows
  refine ⟨j,c,?_⟩
  rw [List.cons_append,List.length_cons,h.count,
    show (ys++(xs++a)).length+1-2=(ys++(xs++a)).length-1 by omega] at e
  rw [len]
  exact e

theorem hook_transfer (p : Fresh (xs++a) s (y::ys)) (len : a.length=2*q) :
    ((xs++a).length-1).factorial*(grow (y::ys) vs).length=
      ds.length*A*(ys++(xs++a)).length.factorial ∧
    ((xs++a).length-1).factorial*(a.length+77)*tax (grow (y::ys) vs)=
      60*ds.length*A*(ys++(xs++a)).length.factorial := by
  obtain ⟨e,g⟩ := p.main h.rows
  rw [h.count] at e
  refine ⟨e,?_⟩
  rw [len,Nat.mul_right_comm _ (2*q+77),g,Nat.mul_comm _ (2*q+77),← Nat.mul_assoc,
    h.family.bill,h.count]
  ring

end Space
end Barrier.Assemble

