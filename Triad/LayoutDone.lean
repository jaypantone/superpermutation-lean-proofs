import Triad.Currency

/-! Existence of the layout and of its display space with the
required cost bounds, simultaneously for every choice of tags. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
variable {S H n j i k l h g t B : ℕ} {b d m : Width}

theorem gap_budget (a : SizedTrack S i n B H) (u : n≤2*g) (v : t≤3^S) :
    depths S H*t+(i+1)^4*(∑ h∈Icc 1 H,
      (edges (arity (digits S B H)) H h).card*3^(22*upper S h))≤g := by
  have h := Nat.mul_le_mul_left ((i+1)^4) (pay_all a.toReach)
  have y := reserve a.toReach v
  have l : 3^B≤(i+1)^4*(capital S*3^B) :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (a:=3) (n:=extra S) (by decide))).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have r := a.lower
  have e : price S i*3^B=4*((i+1)^4*(capital S*3^B)) := by unfold price;ac_rfl
  rw [e] at r
  omega

theorem room (a : SizedTrack S i n B H) (u : n≤2*g) (l : 0<t) (v : t≤3^S) :
    Room (arity (digits S B H)) (setup (digits S B H) H) (digits S B H) (upper S) (depths S)
      g t n i := by
  refine ⟨dimensions a.toReach,fun _ h _ => digits_big a.base h,counter a.toReach a.scale,
    depths_mono _,?_,l,?_,gap_budget a u v⟩
  · intro h p _
    rw [upper_at _ p];omega
  exact fun h p _ => v.trans (Nat.pow_le_pow_right (by decide) (initial p))

theorem priced (a : SizedTrack S i n B H) :
    n≤(12*capital S)*(i+1)^4*volume (digits S B H) H := by
  rw [digits_volume a.toReach]
  apply a.upper.le.trans
  rw [price];exact le_of_eq (by ring)

def minChance (S : ℕ) := delta (extra S)
def maxFee (S : ℕ) : ℝ := 64*((12*capital S:ℕ):ℝ)

structure Ticketed (S g n i t : ℕ) where
  B : ℕ
  H : ℕ
  track : SizedTrack S i n B H
  anchors : n≤2*g
  positive : 0<t
  trials : t≤3^S

namespace Ticketed
variable (F : Ticketed S g n i t)
abbrev s := depths S F.H
abbrev K := arity (digits S F.B F.H)
abbrev c := setup (digits S F.B F.H) F.H

theorem rooms : Room F.K F.c (digits S F.B F.H) (upper S) (depths S) g t n i :=
  room F.track F.anchors F.positive F.trials

variable {α : Type} (tag : α → Tag F.s) (L : Gap.Labels α) (l : 1≤L.size)
def press : Press α g n Display FreeData := F.rooms.equipment.press tag L l

theorem low : (F.press tag L l).low (minChance S) := F.rooms.equipment.low tag L l

theorem high : (F.press tag L l).high (maxFee S*((i:ℝ)+1)^4) :=
  F.rooms.equipment.high tag L l (priced F.track)

end Ticketed
end
end Barrier.Lift.Growth

