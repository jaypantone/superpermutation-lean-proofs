import Triad.Plentiful

/-! Control the root and the weighted number of failed edges at
every height in one track. -/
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

def countFaults (F : Ticketed S g n i t) (h : ℕ) (X : Sampling.Field g F.s) :=
  (edges F.K F.H h).filter (fun a => F.faults h a X)
def over (F : Ticketed S g n i t) (h : ℕ) (X : Sampling.Field g F.s) :=
  if highBand S F.B h then ∃ a∈edges F.K F.H h, F.faults h a X
  else (edges F.K F.H h).card≤rate S h*(F.countFaults h X).card
def excess (F : Ticketed S g n i t) (X : Sampling.Field g F.s) :=
  ∃ h∈Icc 1 F.H, F.over h X

variable {X : Sampling.Field g F.s}
theorem fault_limit (w : ¬F.excess X) (p : 1≤h) (q : h≤F.H) :
    rate S h*(F.countFaults h X).card≤(edges F.K F.H h).card := by
  have v : ¬F.over h X := fun y => w ⟨_,mem_Icc.mpr ⟨p,q⟩,y⟩
  rw [over] at v
  split at v
  · have t : F.countFaults h X=∅ := eq_empty_iff_forall_notMem.mpr (fun a m =>
      v ⟨a,(mem_filter.mp m).1,(mem_filter.mp m).2⟩)
    rw [t,card_empty,mul_zero];exact Nat.zero_le _
  exact (not_le.mp v).le

theorem root_pass (w : ¬F.excess X) (v : a∈edges F.K F.H F.H) :
    ¬F.faults F.H a X := by
  intro p
  refine w ⟨_,mem_Icc.mpr ⟨F.track.pos,le_rfl⟩,?_⟩
  rw [over,ite_eq_left (top_high F.track.toReach)]
  exact ⟨a,v,p⟩

variable (tune : Accuracy S L t D) (fine : 10000000000000000≤D)
    (share : Proportions r L i) (e : IID (r.cell F.s (k+3)) μ)
include tune fine share e

theorem over_prob (p : 1≤h) (q : h≤F.H) :
    μ.prob (F.over h)≤1/3^(100*F.B) := by
  have v := F.track.toReach
  have b : ∀ a∈edges F.K F.H h, μ.prob (F.faults h a)≤1/3^(100000000000*depths S h) :=
    fun _ l => one_edge tune fine share e p q l
  by_cases l : highBand S F.B h
  · unfold over
    simp only [ite_eq_left l]
    exact digit_union μ _ _ (edge_count v p q) (by unfold highBand at l;omega) b
  have d : 4*(rate S h:ℝ)≤3^(100000000000*depths S h) := by
    exact_mod_cast rate_large v.base p
  have y := e.sparse (edges F.K F.H h) (F.faults h)
    (fun a _ => broken_on F.rooms.P (upper S) h a)
    (family_apart _ _) (rate_pos S h)
    (fun a t => (b a t).trans (one_div_le_one_div_of_le
      (by have := rate_pos S h;positivity) d)) (plentiful v p q l)
  unfold over countFaults
  simp only [ite_eq_right l]
  refine y.trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [show 200*F.B=2*(100*F.B) by omega,pow_mul (2:ℝ) 2]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem excess_prob : μ.prob F.excess≤1/3^(99*F.B) := by
  have a := F.track.toReach
  have v := depth_linear a.base a.pos
  have f := a.floor
  have t := a.base
  have c : (Icc 1 F.H).card≤3^F.B := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact le_trans (by omega : F.H≤F.B) (Nat.lt_pow_self (by decide)).le
  exact digit_union μ _ (F.over) c (n:=100*F.B) (by omega)
    (fun _ z => over_prob tune fine share e (mem_Icc.mp z).1 (mem_Icc.mp z).2)

end Ticketed
end
end Barrier.Lift.Growth

