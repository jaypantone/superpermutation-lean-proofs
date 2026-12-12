import Round4.ProjectedGuards
import Round4.TranslatedDiscrepancy

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue
variable {M d r h : Nat} [NeZero M]

/-- Per-name rank comparison between a native phased stationary frame and
the positions of those same guards on a second background circle. -/
def RankComparison (q : Shape (d+1) M) (y : Fin (d+2) → ZMod M) (W : Nat) : Prop :=
  ∃ (shift : ZMod M) (p : Fin (d+2) → Bool) (err : Fin (d+2) → ℤ),
    (∀ i, |err i|≤W) ∧ ∀ i, y i = (q i).val+shift+(p i).toNat+err i

private theorem phase_bit (b : Bool) : (b.toNat:ℤ)≤1 := by cases b <;> decide

/-- Two decompositions of the same physical prefix, each with the native
active-count tolerance, have background ranks at most 52√r+10 apart. -/
theorem common_prefix_ranks (r k M x y u v : Nat) (same : x+u=y+v)
    (first : |(u:ℝ)-k*((x:ℝ)/M)| ≤ 26*√(r:ℝ)+5)
    (second : |(v:ℝ)-k*((y:ℝ)/M)| ≤ 26*√(r:ℝ)+5) :
    |(x:ℝ)-y| ≤ 52*√(r:ℝ)+10 := by
  have equal : (x:ℝ)+u=y+v := by exact_mod_cast same
  obtain ⟨lo,hi⟩ := abs_le.mp first
  obtain ⟨lo',hi'⟩ := abs_le.mp second
  by_cases order : (x:ℝ)≤y
  · rw [abs_of_nonpos (by linarith)]
    have mono := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right order (show 0≤(M:ℝ) by positivity)) (show 0≤(k:ℝ) by positivity)
    linarith
  · rw [abs_of_nonneg (by linarith)]
    have mono := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_of_not_ge order) (show 0≤(M:ℝ) by positivity)) (show 0≤(k:ℝ) by positivity)
    linarith

/-- From rank errors at each foreign stationary site to the centered
scalar gate. The common translation cancels, as does the native raw sum. -/
theorem scalar_of_ranks {q : Shape (d+1) M} {y : Fin (d+2) → ZMod M}
    (raw : RawGeometry r h q) (hr : 4096≤r) (roles : d+3=r)
    (ranks : RankComparison q y (52*⌈√(r:ℝ)⌉₊+10)) :
    (∑ i, y i)-((d+2:Nat):ZMod M)*y 0 ∈ signedBox M (112*r*⌈√(r:ℝ)⌉₊) := by
  obtain ⟨shift,p,e,close,atSite⟩ := ranks
  let t := ⌈√(r:ℝ)⌉₊
  let W := 52*t+10
  let v (i) : ℤ := e i+(p i).toNat
  let error := ∑ j : Fin (d+1), (v j.succ-v 0)
  have eq (i) : y i = (q i).val+shift+(v i:ZMod M) := by
    rw [atSite]; dsimp [v]; push_cast; abel
  have sumBound := raw.coding.gaps.shortSum
  have pos := bias_nonneg q
  have anchor := raw.coding.gaps.anchor
  have id : (∑ i, y i)-((d+2:Nat):ZMod M)*y 0 = ((error + bias q:ℤ):ZMod M) := by
    simp_rw [eq]
    rw [sum_add_distrib,sum_add_distrib,anchor,Int.cast_add error,cast_bias]
    simp only [Fin.val_zero,Nat.cast_zero,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [error]; push_cast
    rw [Fin.sum_univ_succ (fun i : Fin (d+2) => (v i : ZMod M)),sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring
  have tmin : 64≤t := by
    have rr : (4096:ℝ) ≤ r := by exact_mod_cast hr
    have root := sq_sqrt (show 0≤(r:ℝ) by positivity)
    have bound : (64:ℝ)≤(t:ℝ) := (show 64≤√(r:ℝ) by nlinarith [sqrt_nonneg (r:ℝ)]).trans (Nat.le_ceil _)
    exact_mod_cast bound
  have cap (j : Fin (d+1)) : |v j.succ-v 0| ≤ (2*(W:ℤ)+1) := by
    have c0 := abs_le.mp (close 0); have cj := abs_le.mp (close j.succ)
    dsimp only [v,W,t]; push_cast at *; rw [abs_le]
    have := phase_bit (p j.succ); have := phase_bit (p 0); omega
  have cost := sum_le_sum (s := univ) (fun j _ => cap j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cost
  have total : |error| ≤ ((d+1:Nat):ℤ)*(2*(W:ℤ)+1) :=
    (Finset.abs_sum_le_sum_abs (fun j : Fin (d+1) => v j.succ-v 0) univ).trans cost
  rw [id]; apply mem_signedBox; apply (abs_add_le ..).trans
  rw [abs_of_nonneg pos]; apply (add_le_add_left total _).trans
  have intR : (d:ℤ)+3=r := by exact_mod_cast roles
  have intT : (64:ℤ) ≤ t := by exact_mod_cast tmin
  change _ ≤ ((112*r*t:ℕ):ℤ)
  dsimp only [W]; push_cast at sumBound ⊢
  nlinarith [congrArg (fun x:ℤ => x*t) intR, mul_nonneg (show (0:ℤ)≤d by positivity) (show (0:ℤ)≤(t:ℤ)-64 by omega)]

/-- The coarse bare-rank comparison alone protects the arc. This proof
uses both the large incoming gap and separation from zero, so a point
cannot enter the arc by crossing the marked site in the other direction. -/
theorem arc_of_ranks {q : Shape (d+1) M} {y : Fin (d+2) → ZMod M}
    (raw : RawGeometry r h q) (hr : 0<r) (ranks : RankComparison q y r) :
    ∀ j : Fin (d+1), y j.succ ∉ precedingArc (y 0) (h-4*r) := by
  obtain ⟨shift,p,err,close,site⟩ := ranks
  intro j hit
  obtain ⟨b,hb,eq⟩ := mem_image.mp hit
  have bb := mem_range.mp hb
  let e : ℤ := -((b:ℤ)+1)+err 0-err j.succ+(p 0).toNat-(p j.succ).toNat
  have signed : ((q j.succ).val:ZMod M)=e := by
    rw [site 0,site j.succ,raw.coding.gaps.anchor] at eq
    dsimp [e]; push_cast at eq ⊢
    simp only [Fin.val_zero,Nat.cast_zero,zero_add] at eq
    linear_combination -eq
  have c0 := abs_le.mp (close 0); have cj := abs_le.mp (close j.succ)
  have b0 := phase_bit (p 0); have bj := phase_bit (p j.succ)
  have lo : -(h:ℤ)<e := by dsimp [e]; omega
  have hi : e≤2*(r:ℤ) := by dsimp [e]; omega
  by_cases nonneg : 0≤e
  · have big : 2*(r:ℤ) ≤ 6*((1000000*r:Nat):ℤ)+20 := by
      push_cast; nlinarith [sq_nonneg ((r:ℤ)-1)]
    have z := raw.zeroSeparated 0 j.succ (Fin.succ_ne_zero j).symm e (by rw [abs_of_nonneg nonneg]; exact hi.trans big)
    apply z; simpa only [raw.coding.gaps.anchor,Fin.val_zero,Nat.cast_zero,sub_zero] using signed
  · have final := raw.wrapRange.1
    have ord : (q j.succ).val ≤ (q (Fin.last (d+1))).val := raw.sorted.monotone (Fin.le_last _)
    have bound := (q (Fin.last (d+1))).isLt
    have ne : (0:ℤ)<(q j.succ).val-e := by omega
    have less : ((q j.succ).val:ℤ)-e < M := by omega
    have divides := (ZMod.intCast_eq_intCast_iff_dvd_sub e ((q j.succ).val:ℤ) M).mp (by simpa using signed.symm)
    exact (not_le_of_gt less) (Int.le_of_dvd ne divides)

end Round4.GuardSampling
