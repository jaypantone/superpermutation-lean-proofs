import Triad.CountSingles

/-! A uniform exceptional-probability bound before conditioning. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {S H n j i k l h g t B D L : ℕ} {b d m : Width} {K : Arity} {c : Config}
  {a : Branch} {z : Box} {u : Display} {r : Rates}
namespace Ticketed
variable {F : Ticketed S g n i t} {μ : Lottery (Sampling.Field g F.s)}
variable {α : Type} {X : Sampling.Field g F.s} {x : Branch} {p : Job}
  {tag : α → Tag F.s} {W : Gaps α g} {M : Lift.Mask g}

variable {A : ℕ}
def exception (F : Ticketed S g n i t) (A : ℕ) (X : Sampling.Field g F.s) :=
  F.excess X ∨ shortfall A X

theorem typical (m : Models X tag W M) (w : ¬F.exception A X) (lab : Gap.Labels α)
    (u : lab.size=(A:ℤ)) (p : 1≤lab.size) :
    (F.press tag lab p).typical W M := by
  refine ⟨health (fun a => w (Or.inl a)) m _ _,?_⟩
  change lab.size≤2*((Gap.isolated W).card:ℤ)
  rw [u]
  have a : A≤2*(univ.filter (fun j => Alone (X j))).card :=
    le_of_not_gt fun h => w (Or.inr h)
  exact_mod_cast a.trans (Nat.mul_le_mul_left 2 m.enough)

theorem margin (F : Ticketed S g n i t) : (n:ℝ)^20≤3^(99*F.B) := by
  have b := Nat.pow_le_pow_left F.track.scale 20
  rw [←pow_mul] at b
  exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide) (by omega : 2*F.B*20≤99*F.B))

variable (tune : Accuracy S L t D) (fine : 10000000000000000≤D)
    (share : Proportions r L i) (e : IID (r.cell F.s (k+3)) μ)
include tune fine share e

theorem exception_prob (v : Abundant r g A n) :
    (n:ℝ)^20*μ.prob (F.exception A)≤2 := by
  have h := two_events μ F.excess (shortfall A) (R:=F.exception A) (fun _ a => a)
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤n^20)).trans ?_
  rw [mul_add]
  have q : (n:ℝ)^20*μ.prob F.excess≤1 := by
    have t := mul_le_mul F.margin (excess_prob tune fine share e) (μ.prob_pos _) (by positivity)
    rw [mul_one_div,div_self (by positivity)] at t
    exact t
  linarith only [q,e.short_prob v]

end Ticketed
end
end Barrier.Lift.Growth

