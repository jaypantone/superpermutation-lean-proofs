import Triad.Sweep

/-! The cyclic time arithmetic and the valid range of the finite
clock hold at intermediate final cuts in both directions. -/
namespace Barrier.Tail
open Clock
variable {A k i x : ℕ}

theorem high_clock (pos : 0<A) (u : i≤length k) :
    boundary A i x / A^k=x/A^k := by
  let m := (i-3)/2
  have hi : m≤k := by unfold m; unfold length at u; omega
  have e : A^k=A^m * A^(k-m) := by rw [← Nat.pow_add,Nat.add_sub_of_le hi]
  rw [e,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,boundary,accumulated pos,
    high (Nat.pow_pos pos)]

theorem valid_clock (pos : 0<A) (u : i≤length k) :
    boundary A i x<A^k ↔ x<A^k := by
  have l : A^k≠0 := (Nat.pow_pos pos).ne'
  have e := congrArg (· = 0) (high_clock (x:=x) pos u)
  simpa only [Nat.div_eq_zero_iff,l,false_or] using iff_of_eq e

def subtractTime (t n : ℕ) := (t+64-n%64)%64

theorem short (t n : ℕ) : subtractTime t n < 64 := Nat.mod_lt _ (by decide)

theorem time_return {t : ℕ} (l : t<64) (n : ℕ) :
    (subtractTime t n+n)%64=t := by unfold subtractTime; omega

end Barrier.Tail

namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
variable {α U : Type*} {s t : ℕ} {R : Rig α U s t}
  {K : Arity} {c : Config} {i : ℕ} {a : Setup R.static c} {x y : R.StateAt}

theorem Reach.clock_bound (p : R.Reach K c a i x y) (u : i≤length c.k) :
    y.clock<c.A^c.k ↔ x.clock<c.A^c.k := by rw [p.counter,valid_clock c.pos u]

theorem Reach.retains (p : R.Reach K c a i x y) : y.B=x.B := by
  obtain ⟨_,_,_,_,_,h,rfl⟩ := p
  exact h.data.1

end
end Barrier.Rig

