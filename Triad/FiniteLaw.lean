import Triad.Lottery
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-! Uniform finite sampling and the identity between expected
counts and sums of probabilities. -/
namespace Barrier
noncomputable section
open Finset
open scoped Classical
variable {α β ι : Type}

theorem count_flags (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ((s.filter P).card:ℝ)=∑ j∈s, flag (P j) := by
  rw [card_filter,Nat.cast_sum]
  exact sum_congr rfl fun j _ => by by_cases h : P j <;> simp [flag,h]

namespace Lottery
variable (p : Lottery α)
theorem count (s : Finset ι) (P : ι → α → Prop) :
    p.avg (fun x => ((s.filter (fun j => P j x)).card:ℝ))=∑ j∈s, p.prob (P j) := by
  simp only [count_flags,prob]
  exact p.sum _ _

theorem complement (P : α→Prop) :
    p.prob (fun x => ¬P x)=1-p.prob P := by
  simp only [prob,flag_not,sub,const]

theorem union (s : Finset ι) (P : ι → α → Prop) :
    p.prob (fun x => ∃ i∈s, P i x)≤∑ i∈s, p.prob (P i) := by
  rw [← p.count]
  apply p.mono
  intro x
  by_cases h : ∃ i∈s, P i x
  · rw [flag,ite_eq_left h]
    obtain ⟨i,m,t⟩ := h
    exact_mod_cast (card_pos.mpr (show (s.filter (fun j => P j x)).Nonempty from
      ⟨i,mem_filter.mpr ⟨m,t⟩⟩))
  simp [flag,h]

def uniform (s : Finset α) (h : s.Nonempty) : Lottery α where
  avg f := (∑ i∈s, f i)/s.card
  const t := by
    have k : (s.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ k]
  mono w := div_le_div_of_nonneg_right (sum_le_sum fun j _ => w j) (by positivity)
  add f g := by rw [sum_add_distrib,add_div]
  mul t f := by rw [← mul_sum,mul_div_assoc]
  choice f := by
    obtain ⟨i,r,v⟩ := exists_min_image s f h
    refine ⟨i,(le_div_iff₀ (by exact_mod_cast card_pos.mpr h : (0:ℝ)<s.card)).mpr ?_⟩
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum v

theorem uniform_prob {s : Finset α} (h : s.Nonempty) (P : α → Prop) :
    (uniform s h).prob P=((s.filter P).card:ℝ)/s.card := by
  rw [count_flags];rfl

def all (α : Type) [Fintype α] [Nonempty α] := uniform (univ : Finset α) univ_nonempty

theorem all_avg [Fintype α] [Nonempty α] (f : α → ℝ) :
    (all α).avg f=(∑ x, f x)/Fintype.card α := by
  change (∑ x, f x)/(univ : Finset α).card=_
  rw [card_univ]

theorem uniform_swap {s : Finset β} (h : s.Nonempty) (f : α → β → ℝ) :
    p.avg (fun x => (uniform s h).avg (f x)) =
      (uniform s h).avg (fun y => p.avg fun x => f x y) := by
  change p.avg (fun x => (∑ y∈s, f x y)/s.card)= (∑ y∈s, p.avg (fun x => f x y))/s.card
  simp only [div_eq_mul_inv,p.mul_right]
  exact congrArg (· * _) (p.sum s (fun y x => f x y))

end Lottery
end
end Barrier

