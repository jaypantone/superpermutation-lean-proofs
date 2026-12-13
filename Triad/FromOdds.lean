import Triad.SweepMean

/-! Average a single score before choosing the deletion tests and
the register constants. The loss constant is uniform in the alphabet,
number of tracks, sizes of the boxes and depth of the controller. -/
namespace Barrier.Lift
noncomputable section
open Finset Assemble
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m c : ℕ}
  {F : Fleet α β} {P : Point α g} {R : Relays β g} {B : Catalogue β g}
  {q C : ℝ} {w : List α → ℝ}

namespace Odds
variable {p : Lottery (Design β g a.length)} (h : Odds F a o p q C w)

def coefficient (q C : ℝ) := 3+2*(C*wholeScale q+2)
def score (F : Fleet α β) (a : List α) (o : α) (z : Design β g a.length) :=
  a.length^8*spent F a o z+a.length^2*weight F a o z

include h

theorem mean : p.avg (fun z => (score F a o z:ℝ))≤coefficient q C*(volume a.length:ℝ) := by
  simp only [score,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,p.add,p.mul,coefficient,add_mul]
  exact add_le_add h.rare h.first

theorem select (c : ℕ) (bound : coefficient q C≤c) :
    ∃ z : Design β g a.length, score F a o z≤c*volume a.length := by
  obtain ⟨z,k⟩ := p.choice (fun z => (score F a o z:ℝ))
  have b := k.trans (h.mean.trans (mul_le_mul_of_nonneg_right bound (by positivity)))
  exact ⟨z,by exact_mod_cast b⟩

theorem report (c : ℕ) (bound : coefficient q C≤c) :
    ∃ ls y, Report a ls y c := by
  obtain ⟨z,r⟩ := h.select c bound
  exact z.regular.report (F:=F) h.distinct h.anchor z.disjoint
    ((Nat.le_add_right _ _).trans r) ((Nat.le_add_left _ _).trans r)

end Odds

open SuperpermutationUpperBound

def Samples (q C : ℝ) (a : List α) : Prop :=
  ∃ (β : ℕ→Type) (g : ℕ) (F : Fleet α β) (o : α) (w : List α→ℝ)
    (p : Lottery (Design β g a.length)), Odds F a o p q C w

theorem from_lotteries
    (h : ∃ (q C : ℝ) (K : ℕ), ∀ {n : ℕ} (a : Word n), a.Nodup → K≤a.length →
      a.length%4=0 → Samples q C a) : Upper := by
  obtain ⟨q,C,K,h⟩ := h
  obtain ⟨c,b⟩ := larger (Odds.coefficient q C)
  refine uniform ⟨c,K,fun k l r => ?_⟩
  intro n a nd u
  obtain ⟨_,_,_,_,_,_,t⟩ := h a nd (u.symm ▸ l) (u.symm ▸ r)
  exact t.report _ b

end
end Barrier.Lift

