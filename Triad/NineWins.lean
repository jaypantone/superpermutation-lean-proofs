import Triad.ActualTape

/-! A lower tail bound for the number of good depths. The auxiliary
moment uses the per-depth failure bound as its base. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

theorem trim {P : ℝ} {D d m : ℕ}
    (h : P*(1/3^D)^8≤(3*(1/3^D))^d) (e : m+(8*D+d)≤D*d) :
    P≤1/3^m := by
  rw [div_pow,one_pow,mul_one_div,mul_one_div,div_pow,←pow_mul,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  have v := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) e
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<3^(8*D+d))
  rw [mul_assoc,←pow_add,one_mul]
  by_cases u : P≤0
  · exact (mul_nonpos_of_nonpos_of_nonneg u (by positivity)).trans (by positivity)
  refine (mul_le_mul_of_nonneg_left v (not_le.mp u).le).trans (h.trans ?_)
  rw [pow_add,mul_comm 8 D,mul_comm]

theorem bernoulli {P r : ℝ} (u : 0≤P) (v : P≤1) (a : 0≤r)
    (h : 1-P≤r) : 0≤1+(r-1)*P ∧ 1+(r-1)*P≤3*r := by
  constructor <;> nlinarith

theorem IID.nine (a : IID p μ) (s : Finset β) (E : β → (ι → α) → Prop)
    {f : β → Finset ι} (u : ∀ i∈s, Uses (f i) (E i)) (v : (↑s : Set β).PairwiseDisjoint f)
    {D m : ℕ} (b : ∀ i∈s, μ.prob (fun x => ¬E i x)≤1/3^D)
    (d : m+(8*D+s.card)≤D*s.card) :
    μ.prob (fun x => (s.filter (fun i => E i x)).card < 9)≤1/3^m := by
  let r : ℝ := 1/3^D
  have r0 : 0≤r := by unfold r; positivity
  have r1 : r≤1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have h := weighted μ (fun x => (s.filter (fun i => E i x)).card < 9)
    (fun x => r^(s.filter (fun i => E i x)).card) (b:=r^8)
    (fun _ => pow_nonneg r0 _) (fun x t => pow_le_pow_of_le_one r0 r1 (by omega))
  rw [a.moment r u v] at h
  have q (i) (e : i∈s) := bernoulli (μ.prob_pos (E i)) (μ.prob_le (E i)) r0
    (by rw [←μ.complement];exact b _ e)
  exact trim (h.trans (prod_upper _ _ (fun i e => (q i e).1) (fun i e => (q i e).2))) d

theorem digits_nine {D m d : ℕ} (u : 10000000000000000≤D) (v : 18≤d) (w : m≤120*d) :
    100000050000*m+(8*D+d)≤D*d := by
  have t := Nat.mul_le_mul_right (d-8) u
  simp only [Nat.mul_sub] at t
  rw [Nat.mul_comm D 8] at t
  omega

end
end Barrier.Sampling

