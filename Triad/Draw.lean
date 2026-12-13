import Triad.FirstLaw

/-! The probability of the three possible colors is the same, even
after requiring that the first qualifying gap be unmasked. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}

def ink (S : Finset (Fin g)) (l : Block s) (c : Color) : Field g s → Prop :=
  first S (Qualifies l) (Solid l c)
def painted (S : Finset (Fin g)) (l : Block s) (x : Field g s) :=
  ∃ c∈(univ : Finset Color), ink S l c x

variable {S : Finset (Fin g)} {l : Block s} {c b : Color} {x : Field g s}

theorem ink.single (h : ink S l c x) (q : ink S l b x) : c=b := by
  obtain ⟨i,u,p,e⟩ := h
  obtain ⟨j,v,w,t⟩ := q
  obtain rfl := same_first u v p.yes w.yes e t
  exact p.unique w

theorem ink.depends (S : Finset (Fin g)) (l : Block s) (c : Color) :
    Uses S (ink S l c) := first_depends _ _ _

variable {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}
namespace IID
variable (a : IID (r.cell s (k+3)) μ)
include a

theorem ink_prob (S : Finset (Fin g)) (l : Block s) (c : Color) :
    μ.prob (ink S l c)=r.pairMass l*trials μ S (Qualifies l) := by
  rw [ink,a.first_law S (fun _ q => q.yes),r.solid_mass]

theorem painted_prob (S : Finset (Fin g)) (l : Block s) :
    μ.prob (painted S l)=3*r.pairMass l*trials μ S (Qualifies l) := by
  unfold painted
  rw [union_exact μ _ (ink S l) (fun _ _ _ _ _ u v => u.single v)]
  simp only [a.ink_prob,sum_const,nsmul_eq_mul,card_univ,Color,Fintype.card_fin,
    Nat.cast_ofNat,mul_assoc]

theorem ink_upper (S : Finset (Fin g)) (l : Block s) (c : Color) :
    μ.prob (ink S l c)≤1/3 := by
  have h := μ.prob_le (painted S l)
  rw [a.painted_prob] at h
  rw [a.ink_prob]
  linarith

theorem blank (S : Finset (Fin g)) (l : Block s) :
    μ.prob (fun x => ¬painted S l x)≤
      (1-(r.cell s (k+3)).prob (Qualifies l))^S.card+3*r.z := by
  rw [μ.complement,a.painted_prob]
  have h := mul_le_mul_of_nonneg_right (r.qualifies_upper (k+3) l)
    (trials_pos μ S (Qualifies l))
  let d := (1-(r.cell s (k+3)).prob (Qualifies l))^S.card
  have e : (1-d)*(1-r.z)^3≤3*r.pairMass l*trials μ S (Qualifies l) := by
    rw [mul_right_comm] at h
    rw [a.any_law] at h
    exact h
  have dn : 0≤d := pow_nonneg (sub_nonneg.mpr (Lottery.prob_le _ _)) _
  have z0 := r.outside
  have z1 := r.less
  have c : (1-r.z)^3≤1 := pow_le_one₀ (by linarith) (by linarith)
  have b : 1-3*r.z≤(1-r.z)^3 := by
    linarith [mul_nonneg (sq_nonneg r.z) (show 0≤3-r.z by linarith)]
  change _≤d+_
  linarith only [b,e,mul_le_mul_of_nonneg_left c dn]

end IID
end
end Barrier.Sampling

