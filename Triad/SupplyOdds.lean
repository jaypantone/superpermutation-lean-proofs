import Triad.Accuracy

/-! The factor (i+1)^4 cancels the pair probability loss on track i. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}
variable {L D S m n i h : ℕ}
open Timeline.Job
variable {P : Plot U g s t} {z : Box} {u : U} {l : Block s} {c : Color}
  {X : Field g s} {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}

namespace Accuracy
variable (a : Accuracy S L t D) (e : Proportions r L i)
include a e

theorem demand (u : S≤m) (v : l.level.val < m) :
    (t:ℝ)*3^(D+1)≤((i:ℝ)+1)^4*3^(4*m)*r.pairMass l := by
  rw [Rates.pairMass,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have w := mul_le_mul e.anchors (one_le_pow₀ e.share (n:=2)) (by norm_num)
    (le_trans (by norm_num) e.anchors)
  rw [one_mul] at w
  have q := a.mass_room u (show l.level.val+1≤m by omega)
  calc
    _ ≤ _ := le_mul_of_one_le_right (by positivity) w
    _ = 2*(2*(L:ℝ))^2*t*3^(D+1)*3^(2*(l.level.val+1))*
        (((i:ℝ)+1)^4*r.x*r.y^2) := by ring
    _ ≤ 3^(4*m)*(((i:ℝ)+1)^4*r.x*r.y^2) :=
      mul_le_mul_of_nonneg_right q (by have := r.stop;positivity)
    _ = _ := by ring

theorem no_qualifier (k : ℕ) (u : S≤m) (v : l.level.val < m) :
    (1-(r.cell s (k+3)).prob (Qualifies l))^((i+1)^4*3^(4*m))*(t*3^(D+1))≤1 := by
  let n := (i+1)^4*3^(4*m)
  let p := (r.cell s (k+3)).prob (Qualifies l)
  have b := a.demand e u v
  have c : (t:ℝ)*3^(D+1)≤(n:ℝ)*p := by
    simp only [n,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    exact b.trans (mul_le_mul_of_nonneg_left (r.qualifies_lower _ _) (by positivity))
  exact (mul_le_mul_of_nonneg_left c (pow_nonneg
    (sub_nonneg.mpr (Lottery.prob_le _ _)) n)).trans
      (no_hit_bound (Lottery.prob_pos _ _) (Lottery.prob_le _ _) n)

theorem failure (b : IID (r.cell s (k+3)) μ) (u0 : S≤m) (v : l.level.val < m)
    (w : ∀ j, (batch P z u l j).card=(i+1)^4*3^(4*m)) (c : Color) :
    μ.prob (fun x => ¬struck P z u l c x)≤1/3^D := by
  have h := b.test_bound (P:=P) (z:=z) (u:=u) (l:=l) c
    (fun j => by rw [←w j]; exact b.blank _ _ :
      ∀ j, μ.prob (fun x => ¬painted (batch P z u l j) l x)≤
        (1-(r.cell s (k+3)).prob (Qualifies l))^((i+1)^4*3^(4*m))+3*r.z)
  apply h.trans
  rw [le_div_iff₀ (by positivity)]
  have o := a.no_qualifier e k u0 v
  have q := a.small_mask e
  have f := a.tiny (opp c)
  rw [pow_succ (3:ℝ) D] at o q f
  linarith only [o,q,f]

end Accuracy
end
end Barrier.Sampling

