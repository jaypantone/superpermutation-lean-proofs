import Triad.CompletedPorts
import Triad.HookCases

/-! A closed family counts occurrences, permitting extra rows.
Transport and completion multiply the number of components by at most
the number of ports. On a hook contour the former factor is at most 15. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} {rs us : Rows α} {t : List (Rows α)} {m i j : ℕ}

namespace Closed

theorem nil : Closed ([] : Rows α) 0 := ⟨[],by simp,List.Perm.refl _,le_rfl⟩
theorem one (c : ClosedTrail rs) : Closed rs 1 := ⟨[rs],by simpa,by simp,le_rfl⟩

theorem mono (c : Closed rs i) (e : i≤j) : Closed rs j := by
  obtain ⟨ts,h,f,l⟩ := c
  exact ⟨_,h,f,l.trans e⟩

theorem perm (c : Closed rs i) (e : rs.Perm us) : Closed us i := by
  obtain ⟨ts,h,f,l⟩ := c
  exact ⟨_,h,f.trans e,l⟩

theorem append (c : Closed rs i) (b : Closed us j) : Closed (rs++us) (i+j) := by
  obtain ⟨ts,h,f,l⟩ := c
  obtain ⟨vs,q,a,w⟩ := b
  refine ⟨ts++vs,?_,by rw [List.flatten_append]; exact f.append a,by simp;omega⟩
  intro u e
  exact (List.mem_append.mp e).elim (h u) (q u)

theorem many {β : Type} (xs : List β) (f : β → Rows α)
    (step : ∀ x∈xs, Closed (f x) i) : Closed (xs.flatMap f) (xs.length*i) := by
  induction xs with
  | nil => simpa using (nil (α:=α))
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (step _ List.mem_cons_self).append (ih (fun y e => step y (List.mem_cons_of_mem _ e)))

theorem each (c : Closed rs j) (f : Row α → Rows α)
    (step : ∀ u : Rows α, ClosedTrail u → (∀ r ∈ u, r∈rs) → Closed (u.flatMap f) i) :
    Closed (rs.flatMap f) (j*i) := by
  obtain ⟨ts,h,e,l⟩ := c
  have d := many ts (fun u => u.flatMap f) (i:=i) (fun u w =>
    step u (h _ w) (fun _ a => e.mem_iff.mp (List.mem_flatten.mpr ⟨_,w,a⟩)))
  have eq : ts.flatMap (fun u => u.flatMap f)=ts.flatten.flatMap f := by
    clear e h l d
    induction ts with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [eq] at d
  exact (d.perm (e.flatMap_right f)).mono (Nat.mul_le_mul_right _ l)

theorem complete (c : Closed rs j) (z : α) (n : 3≤m) (ok : Normal m rs) :
    Closed (Completion.packingRows rs z) (j*(m-1)) := by
  obtain ⟨h,rfl⟩ : ∃ h, m=h+2 := ⟨m-2,by omega⟩
  exact c.each (fun r => Completion.completeRows r z)
    (fun _ b e => complete_one z _ n b (fun _ w => ok _ (e _ w)))

open Transport

theorem port (z : α) (n : 3≤m) (c : ClosedTrail rs) (ok : Normal m rs) :
    Closed (packingRows rs z) (Nat.gcd (m-1) (signedExcess rs).natAbs) := by
  obtain ⟨h,rfl⟩ : ∃ h, m=h+2 := ⟨m-2,by omega⟩
  obtain ⟨t,p,e,l,_⟩ := transport_closedTrail_winding z h n c
    (fun _ u => (ok _ u).1) (fun _ u => (ok _ u).2)
  exact ⟨_,p,e,le_of_eq l⟩

theorem lift (c : Closed rs j) (z : α) (n : 3≤m) (ok : Normal m rs) :
    Closed (packingRows rs z) (j*(m-1)) := by
  apply c.each (fun r => rows r z)
  intro u b e
  exact (port z n b (fun _ w => ok _ (e _ w))).mono
    (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))

theorem hook (z : α) (a : ℕ) (c : ClosedTrail rs) (ok : Normal (2*a+16) rs)
    (e : rs.length=a*(2*a+77)) (f : (rs.map Row.charge).sum=60*a) :
    Closed (packingRows rs z) 15 := by
  apply (port z (by omega) c ok).mono
  have diff : (signedExcess rs).natAbs=a*(2*a+77)-60*a := by
    unfold signedExcess
    rw [e,f]
    have := Hooks.translate a
    omega
  rw [diff]
  exact Hooks.at_most_fifteen a

end Closed
end Barrier.Assemble

