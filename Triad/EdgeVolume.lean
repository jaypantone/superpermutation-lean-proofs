import Triad.FieldRoom

/-! Edge counts via a split of the full Cartesian product of
child indices. No rounding loss accumulates across the heights. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width} {K : Arity} {c : Config}

theorem edge_card (K : Arity) (H h : ℕ) :
    (edges K H h).card=∏ i∈Icc h H, K i := by simp only [edges,range_card,card_range]

theorem split_levels (p : 1≤h) (q : h≤H) : Icc 1 H=Icc h H ∪ Icc 1 (h-1) := by
  ext i;simp;omega

theorem apart_levels (p : 1≤h) : Disjoint (Icc h H) (Icc 1 (h-1)) := by
  rw [disjoint_left]
  simp only [mem_Icc]
  omega

theorem edge_product (K : Arity) (p : 1≤h) (q : h≤H) :
    (branches K H).card=(edges K H h).card*(branches K (h-1)).card := by
  rw [branch_card,branch_card,edge_card,split_levels p q,prod_union (apart_levels p)]

theorem volume_split (d : Width) (p : 1≤h) (q : h≤H) :
    3^(total d H)=(∏ i∈Icc h H, 3^d i)*3^(total d (h-1)) := by
  rw [prod_pow_eq_pow_sum,total,total,split_levels p q,sum_union (apart_levels p),pow_add]

theorem edge_upper (p : 1≤h) (q : h≤H) :
    (edges (arity d) H h).card*3^(total d (h-1))≤3^(total d H) := by
  rw [volume_split d p q,edge_card]
  refine Nat.mul_le_mul_right _ (prod_le_prod fun i e => ?_)
  rw [← arity_eq d (p.trans (mem_Icc.mp e).1)]
  omega

theorem edge_lower (a : Reach S B H) (p : 1≤h) (q : h≤H) :
    let d := digits S B H
    3^B ≤ 2*((edges (arity d) H h).card*3^(total d (h-1))) := by
  let d := digits S B H
  have l := (leaf_bounds (dimensions a) (fun _ e _ => digits_big a.base e)).2
  change volume d H≤2*(branches (arity d) H).card at l
  rw [edge_product _ p q,show volume d H=3^B from digits_volume a] at l
  refine l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  change (branches (arity d) (h-1)).card ≤ 3^total d (h-1)
  rw [branch_card,total,←volume_eq]
  unfold volume
  refine prod_le_prod fun i e => ?_
  rw [←arity_eq d (mem_Icc.mp e).1]
  omega

theorem lower_sum (a : Reach S B H) (p : 1≤h) :
    100000*depths S h≤extra S+total (digits S B H) (h-1) := by
  have e := start_lower a.base B H (h-1)
  rw [full_start,Nat.sub_add_cancel p] at e
  exact e

theorem upper_sum (a : Reach S B H) (p : 1≤h) :
    total (digits S B H) (h-1)≤202000*depths S h := by
  have t := (geom a.base (h-1)).2
  rw [Nat.sub_add_cancel p] at t
  rw [digits,fill_eq]
  omega

end
end Barrier.Lift.Growth

