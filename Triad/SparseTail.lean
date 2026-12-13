import Triad.BrokenEdge

/-! Upper tails of counts with rare independent exceptions. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

variable {d N b w : ℕ}

theorem small_power (p : 0<d) : (1+1/(4*(d:ℝ)))^(2*d)≤2 := by
  let x := 1/(4*(d:ℝ))
  have u : 1≤(d:ℝ) := by exact_mod_cast p
  have a : 0≤x := by unfold x;positivity
  have v : x≤1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have y : 1+((2*d:ℕ):ℝ)*(-x)=1/2 := by
    unfold x
    push_cast
    field_simp
    ring
  have h := one_add_mul_le_pow (by linarith : -2≤ -x) (2*d)
  rw [y] at h
  have r : (1+ -x)^(2*d)*(1+x)^(2*d)≤1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  change (1+x)^(2*d)≤2
  linarith only [r,mul_le_mul_of_nonneg_right h (show 0≤(1+x)^(2*d) by positivity)]

theorem upper_tail {P : ℝ} (q : 0≤P) (p : 0<d) (m : 2*d*b≤N) (w0 : N≤d*w)
    (e : P*2^w≤(1+1/(4*d))^N) : P≤1/2^b := by
  have h := pow_le_pow_left₀ (by positivity) e (2*d)
  rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm N,pow_mul _ (2*d) N] at h
  have t := h.trans (pow_le_pow_left₀ (by positivity) (small_power p) N)
  have v : b*(2*d)+N≤w*(2*d) := by
    rw [mul_comm b,mul_comm w]
    have a := Nat.mul_le_mul_left 2 w0
    rw [←mul_assoc] at a
    omega
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) v)
    (pow_nonneg q (2*d))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by positivity : 2*d≠0) (by norm_num)
  rw [one_pow,mul_pow,←pow_mul]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^N)
  rw [one_mul,mul_assoc,←pow_add]
  exact y.trans t

theorem IID.sparse (a : IID p μ) (s : Finset β) (E : β → (ι → α) → Prop)
    {f : β → Finset ι} (u : ∀ i∈s, Uses (f i) (E i)) (v : (↑s : Set β).PairwiseDisjoint f)
    (pos : 0<d) (rare : ∀ i∈s, μ.prob (E i)≤1/(4*d)) (many : 2*d*b≤s.card) :
    μ.prob (fun x => s.card≤d*(s.filter (fun i => E i x)).card)≤1/2^b := by
  have g : ∃ w, s.card≤d*w := ⟨s.card,Nat.le_mul_of_pos_left _ pos⟩
  refine upper_tail (μ.prob_pos _) pos many (Nat.find_spec g) ?_
  have h := weighted μ (fun x => s.card≤d*(s.filter (fun i => E i x)).card)
    (fun x => 2^(s.filter (fun i => E i x)).card) (b:=(2:ℝ)^Nat.find g)
    (fun _ => by positivity) (fun _ m => pow_le_pow_right₀ (by norm_num) (Nat.find_min' g m))
  rw [a.moment 2 u v] at h
  apply h.trans
  refine prod_upper _ _ (fun i _ => ?_) (fun i b => ?_)
  · linarith [μ.prob_pos (E i)]
  linarith [rare i b]

end
end Barrier.Sampling

