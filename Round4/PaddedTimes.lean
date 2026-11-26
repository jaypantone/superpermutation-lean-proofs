import Round4.FilteredTime
import Round4.LocalComponents

namespace Round4.PeriodicRepair
open Finset CoefficientTwoPrecision.RepairIntervals
variable {M m r W : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- Count actual paid cuts by incidence. Each flag is explained by at
least one time/block/slot/mobile tuple. A tuple accounts for one flag
on a fixed outcome, including when other tuples explain the same flag. -/
theorem padded_loss {Ω I : Type} [Fintype Ω] [Fintype I] (flags : Ω → Finset (ZMod M × Flag))
    (E : I → Finset Ω) (label : Ω → I → ZMod M × Flag)
    (explains : ∀ w, flags w⊆(univ.filter (fun i => w∈E i)).image (label w))
    (count : Fintype.card I≤M*W*r^2) (each : ∀ i, m*(E i).card≤513*Fintype.card Ω) :
    let K (w) := (forbiddenCuts (flags w) 393).card
    m*(univ.filter (fun w => M<100*r*K w)).card≤2^28*W*r^3*Fintype.card Ω := by
  classical
  intro K
  let bad := univ.filter (fun w => M<100*r*K w)
  have paid (w) : K w≤787*(univ.filter (fun i => w∈E i)).card :=
    (forbiddenCuts_card (flags w) 393).trans (Nat.mul_le_mul_left _ ((card_le_card (explains w)).trans card_image_le))
  have transpose : (∑ w : Ω, (univ.filter (fun i => w∈E i)).card)=∑ i : I, (E i).card := by
    simp_rw [card_filter]; rw [sum_comm]; simp
  have first : M*bad.card≤100*r*∑ w, K w := by
    calc
      _ = ∑ _w∈bad, M := by simp [Nat.mul_comm]
      _ ≤ ∑ w∈bad, 100*r*K w := sum_le_sum (fun w hw => (mem_filter.mp hw).2.le)
      _ ≤ ∑ w, 100*r*K w := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = _ := (mul_sum ..).symm
  have total : m*(∑ w, K w)≤787*(M*W*r^2)*(513*Fintype.card Ω) := calc
    _ ≤ m*∑ w, 787*(univ.filter (fun i => w∈E i)).card := Nat.mul_le_mul_left _ (sum_le_sum (fun w _ => paid w))
    _ = 787*(∑ i, m*(E i).card) := by rw [← mul_sum,transpose,← mul_sum]; ring
    _ ≤ 787*∑ _i : I, 513*Fintype.card Ω := Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => each i))
    _ ≤ _ := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]; gcongr; exact count
  apply (Nat.mul_le_mul_left_iff (NeZero.pos M)).mp
  calc
    M*(m*bad.card) = m*(M*bad.card) := by ring
    _ ≤ m*(100*r*∑ w, K w) := Nat.mul_le_mul_left _ first
    _ = (100*r)*(m*∑ w, K w) := by ring
    _ ≤ (100*r)*(787*(M*W*r^2)*(513*Fintype.card Ω)) := Nat.mul_le_mul_left _ total
    _ = M*((100*787*513)*W*r^3*Fintype.card Ω) := by ring
    _ ≤ _ := by gcongr <;> norm_num

end Round4.PeriodicRepair

