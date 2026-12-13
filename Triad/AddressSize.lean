import Triad.Dimensions

/-! The ordinary fields are supported at and above the current level,
with field zero always free for temporary data. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem place_zero (a : Sized K c d b) (x : Badge.Good (stock K c) X) (t : i<max 1 X.place.level) :
    placeAt X.place i=0 := by
  unfold placeAt
  split
  · next e =>
    have q := (range_place a x).2.2
    rw [show X.place.level=0 by omega,a.tree.zero] at q
    omega
  exact no_lower x (by omega)

theorem far_zero (a : Sized K c d b) (x : Badge.Good (stock K c) X) (t : c.H < i) :
    placeAt X.place i=0 := by
  have l := (range_place a x).2.1
  rw [placeAt,ite_eq_right (by omega : i≠X.place.level)]
  exact (limb x _ (by omega)).2 t

theorem address_size (a : Sized K c d b) (x : Badge.Good (stock K c) X) : small d (address X) := by
  intro i
  refine fits ?_
  by_cases l : i<max 1 X.place.level
  · rw [place_zero a x l]
    exact Nat.pow_pos (by decide)
  by_cases u : i≤c.H
  · refine lt_of_le_of_lt ?_ (a.arity (by omega) u)
    unfold placeAt
    split
    · next e => rw [e];exact (range_place a x).2.2
    exact ((limb x _ (by omega)).1 u).le
  rw [far_zero a x (by omega)]
  exact Nat.pow_pos (by decide)

theorem bounds_sign (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    X.sign.count<3^b X.place.level ∧ X.sign.terminal<3^b X.place.level := by
  obtain ⟨_,l,t⟩ := range_place a x
  have y := t.trans_lt (a.below le_rfl l)
  rcases x.place with ⟨p,e,o,s⟩|⟨i,_,o,s⟩
  · rw [o] at l y ⊢
    rw [s]
    refine ⟨y,?_⟩
    change oldR p<3^b p.fromLevel
    unfold oldR
    split
    · have h : p.d-1≤p.fromLevel := by unfold fromLevel;split <;> omega
      exact e.returned.trans_lt (a.below h l)
    exact Nat.pow_pos (by decide)
  rw [s,o,Config.mark,signature]
  rw [o] at y
  split
  · have u : c.A≤3^b c.H := by
      rw [a.chunk];exact Nat.pow_le_pow_right (by decide) (a.cover _ a.tree.positive le_rfl)
    have t : 1<3^b c.H := lt_of_le_of_lt (Nat.succ_le_of_lt (a.tree.live _ a.tree.positive le_rfl))
      (a.below le_rfl le_rfl)
    exact ⟨lt_of_lt_of_le (Nat.mod_lt _ c.pos) u,(Clock.carry_le _ _).trans_lt t⟩
  exact ⟨y,Nat.pow_pos (by decide)⟩

theorem options_length {H : ℕ} {B : Latent} {u : Phase}
    (e : B∈options H) (h : u∈stages H) : short (B u) (width u.2) := by
  rw [options,in_range] at e
  exact string_mem.mp (mem_erase.mp (e.1 _ h)).2

theorem sig_fit (a : Sized K c d b) (x : Badge.Good (stock K c) X) (i : ℕ) :
    short (shown X i) (3*b X.place.level+1) := by
  unfold shown showAt
  split
  · obtain ⟨v,h⟩ := bounds_sign a x
    refine sign_fits ((options_length x.B (stages_mem a x)).extend ?_) v h
    have t := a.lower _ (range_place a x).2.1
    change X.place.level+20≤b X.place.level
    omega
  exact fun _ _ => rfl

end
end Barrier.Lift.Wiring

