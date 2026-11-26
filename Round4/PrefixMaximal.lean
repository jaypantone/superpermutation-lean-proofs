import Round4.PrefixBridge
import Mathlib.Data.Nat.Find

namespace Round4.Catalogue
open Finset
variable {J d : Nat}
attribute [local instance 10] Classical.propDecidable

def firstCross (σ z : ℝ) (x : Nat) (w : Fin d → Fin J) : Prop :=
  z ≤ σ*centered w x ∧ ∀ y<x, σ*centered w y < z

private theorem first_stable (σ z : ℝ) (x : Nat) :
    TailStable (univ.filter (firstCross (d := d) (J := J) σ z x)) x := by
  intro a b ha hb w hw
  obtain ⟨hit,prior⟩ := (mem_filter.mp hw).2
  have same (y) (hy : y≤x) : centered (Equiv.swap a b ∘ w) y = centered w y := by
    simp only [centered,swap_count_before w a b (hy.trans ha) (hy.trans hb)]
  exact mem_filter.mpr ⟨mem_univ _,by rw [same x le_rfl]; exact hit,
    fun y hy => by rw [same _ hy.le]; exact prior _ hy⟩

/-- At a first crossing in the first half of the line, the contribution
to the terminal sum of squares is at least z²/4 for each crossing draw. -/
private theorem crossing_energy (σ z : ℝ) (sign : σ^2=1) (zp : 0≤z)
    {x T : Nat} (xT : x≤T) (half : 2*T≤J) (jp : 0<J) :
    let E := univ.filter (firstCross (d := d) (J := J) σ z x)
    z^2*(E.card:ℝ) ≤ 4*∑ w∈E, (centered w T)^2 := by
  let E := univ.filter (firstCross (d := d) (J := J) σ z x)
  let Z (y : Nat) := ∑ w∈E, centered w y
  have bridge : ((J:ℝ)-x)*Z T = ((J:ℝ)-T)*Z x := prefix_bridge xT (by omega) (by omega) (first_stable σ z x)
  have bound : (E.card:ℝ)*z ≤ σ*Z x := by
    have m := sum_le_sum (s := E) (f := fun _ => z) (g := fun w => σ*centered w x)
      (fun w hw => ((mem_filter.mp hw).2 : firstCross σ z x w).1)
    simpa [Z,nsmul_eq_mul,← mul_sum] using m
  have xx : (x:ℝ) < J := by exact_mod_cast (show x<J by omega)
  have hh : 2*(T:ℝ) ≤ J := by exact_mod_cast half
  have small : (J:ℝ)-x ≤ 2*((J:ℝ)-T) := by linarith [show 0≤(x:ℝ) by positivity]
  have b2 : (E.card:ℝ)*z ≤ 2*(σ*Z T) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr xx)).mp
    have h1 := mul_le_mul_of_nonneg_right small (show 0≤(E.card:ℝ)*z by positivity)
    have h2 := mul_le_mul_of_nonneg_left bound (show 0≤(J:ℝ)-T by linarith [show 0≤(T:ℝ) by positivity])
    linear_combination (norm := nlinarith only [h1,h2]) -2*σ*bridge
  have pos := sum_nonneg (s := E) (fun w _ => sq_nonneg (2*centered w T-σ*z))
  have expand (w : Fin d → Fin J) : (2*centered w T-σ*z)^2 = 4*(centered w T)^2 - 4*σ*z*centered w T + z^2 := by
    linear_combination z^2*sign
  simp only [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at pos
  change z^2*(E.card:ℝ) ≤ _
  dsimp only [Z] at b2
  nlinarith [mul_le_mul_of_nonneg_right b2 zp]

noncomputable def crossed (d J T : Nat) (σ z : ℝ) : Finset (Fin d → Fin J) :=
  univ.filter fun w => ∃ x≤T, z ≤ σ*centered w x

/-- Finite maximal tail estimate for either sign on half of the truncated
line. It bounds the first crossing by the exact midpoint variance. -/
theorem half_prefix_loss (d J T : Nat) (σ z : ℝ) (sign : σ^2=1) (zp : 0≤z) (jp : 0<J)
    (half : 2*T≤J) :
    z^2*((crossed d J T σ z).card:ℝ) ≤ (J:ℝ)^d*d := by
  classical
  let E x := univ.filter (firstCross (d := d) (J := J) σ z x)
  let I := range (T+1)
  let A := crossed d J T σ z
  have equal : A = I.biUnion E := by
    ext w; constructor
    · intro hw
      obtain ⟨x,hx,hit⟩ := (mem_filter.mp hw).2
      let P y := z≤σ*centered w y
      have e : ∃ y, P y := ⟨x,hit⟩
      have least := Nat.find_min' e hit
      exact mem_biUnion.mpr ⟨Nat.find e,mem_range.mpr (by omega),mem_filter.mpr
        ⟨mem_univ _,Nat.find_spec e,fun y hy => lt_of_not_ge (Nat.find_min e hy)⟩⟩
    · intro hw; obtain ⟨x,hx,m⟩ := mem_biUnion.mp hw
      exact mem_filter.mpr ⟨mem_univ _,x,by have := mem_range.mp hx; omega,
        ((mem_filter.mp m).2 : firstCross σ z x w).1⟩
  have disjoint : Set.PairwiseDisjoint (I : Set Nat) E := by
    intro x _ y _ ne; apply disjoint_left.mpr; intro w wx wy
    obtain ⟨hx,bx⟩ := (mem_filter.mp wx).2
    obtain ⟨hy,by'⟩ := (mem_filter.mp wy).2
    rcases lt_or_gt_of_ne ne with l|l
    · exact (not_lt_of_ge hx) (by' x l)
    · exact (not_lt_of_ge hy) (bx y l)
  have vt := (prefix_moments d T jp (by omega : T≤J)).2
  have cap : 4*∑ w : Fin d → Fin J, (centered w T)^2 ≤ (J:ℝ)^d*d := by
    rw [vt]
    have t := sq_nonneg (2*((T:ℝ)/J)-1)
    nlinarith [mul_nonneg (show 0≤(J:ℝ)^d*d by positivity) t]
  have all := sum_le_sum (s := I) (f := fun x => z^2*((E x).card:ℝ))
    (g := fun x => 4*∑ w∈E x, (centered w T)^2)
    (fun x hx => crossing_energy σ z sign zp (by have := mem_range.mp hx; omega : x≤T) half jp)
  rw [← mul_sum,← mul_sum,← sum_biUnion disjoint,← equal] at all
  have c : (A.card:ℝ) = ∑ x∈I, ((E x).card:ℝ) := by rw [equal,card_biUnion disjoint,Nat.cast_sum]
  rw [← c] at all
  apply all.trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun w _ _ => sq_nonneg _)) (by norm_num : (0:ℝ)≤4)).trans cap

end Round4.Catalogue
