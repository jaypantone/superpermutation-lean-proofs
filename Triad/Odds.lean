import Triad.FaultInjection
import Triad.FiniteLaw

/-! Local probabilistic hypotheses for one order and one
stationary deletion. All types here are finite or can be sampled
by a finite lottery. -/
namespace Barrier.Lift
noncomputable section
open Finset Assemble
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m c : ℕ}
  {F : Fleet α β} {P : Point α g} {R : Relays β g} {B : Catalogue β g}
  {q C : ℝ} {w : List α → ℝ}

structure Design (β : ℕ → Type) (g k : ℕ) where
  R : Relays β g
  B : Catalogue β g
  regular : B.Regular R k
  disjoint : DisjointRuns R

def passes (F : Fleet α β) (i : ℕ) (P : Point α g) (D : List α)
    (z : Design β g m) := Started F z.B i P ∧ Leads F z.R D i

def spent (F : Fleet α β) (a : List α) (o : α) (z : Design β g m) :=
  (losses F z.R a o).card+totalFaults F a o z.B
def weight (F : Fleet α β) (a : List α) (o : α) (z : Design β g m) :=
  totalSweeps F z.R a o z.B

structure Odds (F : Fleet α β) (a : List α) (o : α)
    (p : Lottery (Design β g a.length)) (q C : ℝ) (w : List α → ℝ) : Prop where
  distinct : a.Nodup
  anchor : o∈a
  size : 2≤a.length
  tracks : F.count≤a.length
  inhabited : ∀ i<F.count, 0<(residents F a i).card
  decay : 0≤q ∧ q<1
  rate : (a.length:ℝ)^8*q^F.count≤1
  positive : 0≤C
  harmless : ∀ D∈orders a o, 0≤w D
  budget : (a.length:ℝ)^8*(∑ D∈orders a o, w D)≤(volume a.length:ℝ)
  none : ∀ D∈orders a o, p.prob (fun z => ¬ Wins F z.R D)≤q^F.count+w D
  stalled : ∀ D∈orders a o, p.prob (fun z => Fault F a o z.B D)≤w D
  root : ∀ i<F.count, ∀ P∈station F a o i g, ∀ m<a.length-1,
    (a.length:ℝ)*(residents F a i).card*p.prob (passes F i P (expand P m)) ≤
    C*((i:ℝ)+1)^4*q^i+(a.length:ℝ)*(residents F a i).card*w (expand P m)

namespace Odds
variable {p : Lottery (Design β g a.length)} (h : Odds F a o p q C w)
include h

theorem no_winner : p.avg (fun z => ((losses F z.R a o).card:ℝ)) ≤
    (volume a.length:ℝ)*q^F.count+∑ D∈orders a o, w D := by
  rw [losses_eq]
  have s := sum_le_sum h.none
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,orders_card h.distinct h.anchor] at s
  exact s
where
  losses_eq : p.avg (fun z => ((losses F z.R a o).card:ℝ))=
      ∑ D∈orders a o, p.prob (fun z => ¬ Wins F z.R D) :=
    by simp only [losses,count_flags,Lottery.prob]; exact p.sum _ _

theorem no_exit : p.avg (fun z => (totalFaults F a o z.B:ℝ)) ≤ ∑ D∈orders a o, w D := by
  refine le_trans (p.mono (g:=fun z => (((orders a o).filter (Fault F a o z.B)).card:ℝ))
    (fun z => by exact_mod_cast fault_bound h.anchor F z.B)) ?_
  rw [p.count (orders a o) (fun D z => Fault F a o z.B D)]
  exact sum_le_sum h.stalled

theorem rare : (a.length:ℝ)^8*p.avg (fun z => (spent F a o z:ℝ)) ≤
    3*(volume a.length:ℝ) := by
  simp only [spent,Nat.cast_add,p.add]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h.no_winner h.no_exit)
    (by positivity)) ?_
  have b := mul_le_mul_of_nonneg_left h.rate (Nat.cast_nonneg (α:=ℝ) (volume a.length))
  linarith only [h.budget,b]

end Odds
end
end Barrier.Lift

