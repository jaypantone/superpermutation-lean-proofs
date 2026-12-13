import Triad.RootAverage
import Triad.Moment

/-! Atypical orders can be charged in full in estimating sweeps.
The suppression by earlier tracks is needed only on typical orders. -/
namespace Barrier.Lift
noncomputable section
open Finset Assemble
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m c : ℕ}
  {F : Fleet α β} {P : Point α g} {R : Relays β g} {B : Catalogue β g}
  {q C : ℝ} {w : List α → ℝ}

namespace Odds
variable {p : Lottery (Design β g a.length)} (h : Odds F a o p q C w)

theorem equation : p.avg (fun z => (weight F a o z:ℝ))=
    ∑ i∈range F.count, ((i:ℝ)+2)*roots p F a o i := by
  simp only [weight,totalSweeps,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [p.sum (range F.count) (fun i z => ((i:ℝ)+2)*((picked F z.R a o z.B i).card:ℝ))]
  simp only [p.mul,roots]

theorem residents_le (F : Fleet α β) (a : List α) (i : ℕ) : (residents F a i).card≤a.length :=
  (List.toFinset_card_le _).trans List.filter_sublist.length_le

include h

theorem expense :
    (∑ i∈range F.count, ((i:ℝ)+2)*a.length*(residents F a i).card) ≤ 2*(a.length:ℝ)^8 := by
  have n : (1:ℝ)≤a.length := by exact_mod_cast (le_trans (by decide : 1≤2) h.size)
  have c : (F.count:ℝ)≤a.length := by exact_mod_cast h.tracks
  calc
    _ ≤ ∑ _∈range F.count, (2*(a.length:ℝ)*a.length*a.length) := by
      apply sum_le_sum
      intro i m
      have l : (i:ℝ)+1≤a.length := by exact_mod_cast (mem_range.mp m).trans_le h.tracks
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by exact_mod_cast residents_le _ _ _) (by positivity) (by positivity)
    _ = (F.count:ℝ)*(2*(a.length:ℝ)*a.length*a.length) := by
      rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (a.length:ℝ)*(2*(a.length:ℝ)*a.length*a.length) :=
      mul_le_mul_of_nonneg_right c (by positivity)
    _ = 2*(a.length:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ n (by decide)) (by norm_num)

theorem factor :
    (a.length:ℝ)*((a.length-1:ℕ):ℝ)*p.avg (fun z => (weight F a o z:ℝ))
      ≤ (volume a.length:ℝ)*(C*wholeScale q+2) := by
  let k := (a.length:ℝ)
  let W := ∑ D∈orders a o, w D
  let Ω := (volume a.length:ℝ)
  have c := h.positive
  have z : 0≤W := sum_nonneg h.harmless
  have e : 0≤Ω := Nat.cast_nonneg _
  rw [equation,mul_sum]
  calc
    _ ≤ ∑ i∈range F.count, (Ω*C*feeScale q i+
        ((i:ℝ)+2)*k*(residents F a i).card*W) := by
      apply sum_le_sum
      intro i m
      have b := mul_le_mul_of_nonneg_left (h.each (mem_range.mp m)) (by positivity : 0≤(i:ℝ)+2)
      unfold feeScale Ω k W
      linarith only [b]
    _ = Ω*C*(∑ i∈range F.count, feeScale q i)+
        (∑ i∈range F.count, ((i:ℝ)+2)*k*(residents F a i).card)*W := by
      rw [sum_add_distrib,← mul_sum,← sum_mul]
    _ ≤ Ω*C*wholeScale q+2*k^8*W :=
      add_le_add (mul_le_mul_of_nonneg_left (fee_bound h.decay.1 h.decay.2 _) (by positivity))
        (mul_le_mul_of_nonneg_right h.expense z)
    _ ≤ _ := by unfold Ω k W;linarith only [h.budget]

theorem first :
    (a.length:ℝ)^2*p.avg (fun z => (weight F a o z:ℝ)) ≤
    2*(C*wholeScale q+2)*(volume a.length:ℝ) := by
  have b : (a.length:ℝ) ≤ 2*((a.length-1:ℕ):ℝ) := by
    have := h.size
    exact_mod_cast (show a.length ≤ 2*(a.length-1) by omega)
  have v := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) a.length)
  have z : 0≤p.avg (fun z => (weight F a o z:ℝ)) := p.nonneg (fun _ => Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right v z,h.factor]

end Odds
end
end Barrier.Lift

