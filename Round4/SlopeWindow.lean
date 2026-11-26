import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Round4.Catalogue
open Finset
variable {M : Nat} [NeZero M]

/-- Circular scalar window of T consecutive residues, including its start. -/
def slopeWindow (r : Nat) (start : ZMod M) (T : Nat) : Finset (ZMod M) :=
  univ.filter fun v => ∃ j ∈ range T, (r:ZMod M)*v = start+j

/-- Under the stage padding r divides M. A window witness j is determined
by its r-site bin because its residue mod r is fixed. Within that witness,
v is determined by its M/r-site bin. This also covers windows at the seam. -/
theorem slope_count (r : Nat) (hr : 0 < r) (div : r ∣ M) (start : ZMod M) (T : Nat) :
    (slopeWindow r start T).card ≤ T+r := by
  classical
  obtain ⟨period,hM⟩ := div
  have hp : 0 < period := by
    by_contra! zero; have := NeZero.pos M; simp_all
  let E := slopeWindow r start T
  have wit (v : E) : ∃ j < T, (r:ZMod M)*v.val = start + j := by
    obtain ⟨j,hj,eq⟩ := (mem_filter.mp v.property).2
    exact ⟨j,mem_range.mp hj,eq⟩
  choose j small eq using wit
  have cong (v : E) : Nat.ModEq M (r*v.val.val) (start.val+j v) := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa using eq v
  let id (v : E) : Fin (T/r+1) × Fin r :=
    (⟨j v / r,by have h : j v/r ≤ T/r := Nat.div_le_div_right (small v).le; omega⟩,
     ⟨v.val.val / period,(Nat.div_lt_iff_lt_mul hp).mpr (hM ▸ v.val.val_lt)⟩)
  have inj : Function.Injective id := by
    intro u v same
    have jq : j u / r = j v / r := congrArg (fun a => a.1.val) same
    have vq : u.val.val / period = v.val.val / period := congrArg (fun a => a.2.val) same
    have divide : r ∣ M := ⟨_,hM⟩
    have smallMod (w : E) : Nat.ModEq r 0 (start.val+j w) := by
      simpa [Nat.ModEq] using (cong w).of_dvd divide
    have jr := Nat.ModEq.add_left_cancel' start.val ((smallMod u).symm.trans (smallMod v))
    change j u % r = j v % r at jr
    have ju := Nat.mod_add_div (j u) r
    have jv := Nat.mod_add_div (j v) r
    have jeq : j u = j v := by rw [jr,jq] at ju; omega
    have vr : Nat.ModEq period u.val.val v.val.val := by
      apply Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt hr)
      rw [← hM]
      exact (cong u).trans (jeq ▸ (cong v).symm)
    apply Subtype.ext; apply ZMod.val_injective M
    have vu := Nat.mod_add_div u.val.val period
    rw [show u.val.val%period = v.val.val%period from vr,vq] at vu
    exact vu.symm.trans (Nat.mod_add_div v.val.val period)
  have bound := Fintype.card_le_of_injective id inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at bound
  apply bound.trans
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self T r) r

/-- Encode the two ordinary sites by a positive spacing and its right
endpoint. Values of v are tested modulo M in the original circular window. -/
def exceptionalPairs (r h : Nat) (start : ZMod M) (T : Nat) : Finset (ZMod M × ZMod M) :=
  (range h).biUnion fun e =>
    (slopeWindow r (start+((e+1:Nat):ZMod M)) T).image fun v => (v-((e+1:Nat):ZMod M),v)

theorem pair_mem {r h T u v : Nat} (spacing : u < v) (close : v-u ≤ h)
    (start : ZMod M) (test : ∃ j < T,
      (u:ZMod M) + ((r-1:Nat):ZMod M)*v = start+j) (hr : 0 < r) :
    ((u:ZMod M),(v:ZMod M)) ∈ exceptionalPairs r h start T := by
  obtain ⟨j,hj,eq⟩ := test
  let e := v-u-1
  have eg : e+1 = v-u := by dsimp [e]; omega
  have rc : ((r-1:Nat):ZMod M) = (r:ZMod M)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  refine mem_biUnion.mpr ⟨e,mem_range.mpr (by omega),mem_image.mpr ⟨v,?_,?_⟩⟩
  · refine mem_filter.mpr ⟨mem_univ _,j,mem_range.mpr hj,?_⟩
    rw [eg,Nat.cast_sub spacing.le]
    rw [rc] at eq
    linear_combination eq
  · rw [eg,Nat.cast_sub spacing.le]; congr 1; abel

theorem exceptional_pairs_count (r h : Nat) (hr : 0 < r) (div : r ∣ M) (start : ZMod M)
    (long : 22*r+2 < h) : (exceptionalPairs r h start (2*h+20*r+1)).card ≤ 6*h^2 := by
  let T := 2*h+20*r+1
  have cap := card_biUnion_le_card_mul (range h)
    (fun e => (slopeWindow r (start+((e+1:Nat):ZMod M)) T).image (fun v => (v-((e+1:Nat):ZMod M),v)))
    (6*h) (fun e _ => card_image_le.trans ((slope_count r hr div _ T).trans (by dsimp [T]; omega)))
  simpa [exceptionalPairs,T,pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cap

end Round4.Catalogue
