import Triad.Draw

/-! Elementary bounds for finite experiments. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

theorem bounded_union (p : Lottery α) (S : Finset ι) (E : ι → α → Prop) {c : ℝ}
    (e : ∀ i∈S, p.prob (E i)≤c) :
    p.prob (fun x => ∃ i∈S, E i x)≤S.card*c := by
  apply (p.union S E).trans
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S (fun i => p.prob (E i)) c e

theorem two_events (p : Lottery α) {R : α → Prop} (A B : α → Prop)
    (e : ∀ x, R x → A x ∨ B x) : p.prob R≤p.prob A+p.prob B := by
  rw [Lottery.prob,Lottery.prob,Lottery.prob,←p.add]
  refine p.mono fun x => ?_
  by_cases h : R x
  · rcases e _ h with a|b
    · exact (flag_mono (P:=R x) (fun _ => a)).trans (le_add_of_nonneg_right (flag_pos _))
    exact (flag_mono (P:=R x) (fun _ => b)).trans (le_add_of_nonneg_left (flag_pos _))
  simpa [flag,h] using add_nonneg (flag_pos (A x)) (flag_pos (B x))

theorem prod_upper (S : Finset ι) (F : ι → ℝ) {c : ℝ}
    (u : ∀ i∈S, 0≤F i) (v : ∀ i∈S, F i≤c) : ∏ i∈S, F i≤c^S.card :=
  (prod_le_prod₀ u v).trans (prod_const c).le

theorem no_hit_bound {x : ℝ} (h : 0≤x) (l : x≤1) (n : ℕ) :
    (1-x)^n*(n*x)≤1 := by
  have t := one_add_mul_le_pow (by linarith : -2≤x) n
  have e : (n:ℝ)*x≤(1+x)^n := by linarith
  have a : 0≤1-x := by linarith
  refine (mul_le_mul_of_nonneg_left e (pow_nonneg a n)).trans ?_
  rw [←mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith)

theorem weighted (p : Lottery α) (P : α → Prop) (f : α → ℝ) {b : ℝ}
    (n : ∀ x, 0≤f x) (e : ∀ x, P x → b≤f x) : p.prob P*b≤p.avg f := by
  rw [Lottery.prob,←p.mul_right]
  refine p.mono fun x => ?_
  by_cases h : P x
  · simpa [flag,h] using e _ h
  simpa [flag,h] using n x

end
end Barrier.Sampling

