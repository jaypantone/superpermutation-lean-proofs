import Triad.TrackScale

/-! Verify the single-track sizes simultaneously, including the
last and thinnest track. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {n i j g S L A T D t M : ℕ} {q : ℝ}

namespace WindowSize
variable (w : WindowSize S L n T)
include w

theorem count : T≤n := (Nat.le_self_pow (by decide : 16≠0) T).trans w.lower
theorem size : 2≤n := w.two.trans w.count
theorem space : spent n L T<n := enough_anchors w.dilute w.size _
theorem degree {j : ℕ} (u : j≤16) : T^j≤n :=
  (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0<2) w.two) u).trans w.lower

theorem paid (e : i<T) : (3*price S i)^2≤n := by
  have v := Nat.mul_le_mul w.room (Nat.pow_le_pow_left (show i+1≤T from e) 4)
  have u : 3*price S i≤T^5 := by
    rw [price,pow_succ' T 4]
    exact le_trans (le_of_eq (by ring)) v
  have c := Nat.pow_le_pow_left u 2
  rw [←pow_mul] at c
  exact c.trans (w.degree (by decide))

theorem fraction (e : i<T) : 4*divisor L i^2≤n := by
  have v := Nat.mul_le_mul w.small (Nat.pow_le_pow_left e 2)
  have h : divisor L i≤T^3 := by rwa [pow_succ' T 2]
  have q := Nat.mul_le_mul (Nat.pow_le_pow_left w.two 2) (Nat.pow_le_pow_left h 2)
  rw [←pow_mul,←pow_add] at q
  exact q.trans (w.degree (by decide))

theorem strip (e : i<T) : Shares L i (n-spent n L T) (amount n L i) n := by
  have p : 0<divisor L i := by
    have h := w.dilute
    unfold divisor;exact Nat.mul_pos (by omega) (by positivity)
  have v := w.fraction e
  have y := resident_square p v w.size
  have t := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp ((w.degree (by decide)).trans y)
  refine ⟨reserve_le w.dilute _ _,?_,spend_share p v,lt_of_lt_of_le
    ((by decide : 0<2).trans_le w.two) t,y,w.single _ t⟩
  rw [Nat.sub_sub_self w.space.le]
  exact spent_le _ _ _

end WindowSize
end
end Barrier.Lift.Growth

