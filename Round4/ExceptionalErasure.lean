import Round4.ErasureDegree

namespace Round4.Catalogue
open Finset

variable {nOrd M g : Nat} [NeZero M]

def bitShift (δ : Fin (nOrd+1) → Bool) (i : Fin (nOrd+1)) : Int :=
  ((δ i).toNat : Int) - (δ 0).toNat

def signedMean (δ : Fin (nOrd+1) → Bool) : Int :=
  (∑ i, ((δ i).toNat : Int)) - (nOrd+1 : Int)*(δ 0).toNat

theorem bitShift_bounds (δ : Fin (nOrd+1) → Bool) (i) :
    -1 ≤ bitShift δ i ∧ bitShift δ i ≤ 1 := by
  unfold bitShift; cases δ i <;> cases δ 0 <;> decide

theorem signedMean_bounds (δ : Fin (nOrd+1) → Bool) :
    -((nOrd:ℤ)+1) ≤ signedMean δ ∧ signedMean δ ≤ nOrd+1 := by
  have h : (∑ i, ((δ i).toNat : Int)) ≤ ∑ _i : Fin (nOrd+1), (1 : Int) :=
    sum_le_sum (fun i _ => by cases δ i <;> decide)
  have lo : 0 ≤ ∑ i, ((δ i).toNat : Int) := sum_nonneg (fun i _ => by positivity)
  simp at h
  unfold signedMean; cases δ 0 <;> simp <;> omega

omit [NeZero M] in
theorem cast_signedMean (δ : Fin (nOrd+1) → Bool) : ((signedMean δ : Int) : ZMod M) = phaseSum δ := by
  simp [signedMean,phaseSum]

omit [NeZero M] in
theorem site_signed (q : Shape nOrd M) (δ) (y : ZMod M) (i) :
    site q δ y i = (q i).val + (bitShift δ i : ZMod M) + y := by
  simp [site,bitShift]; ring

/-- Both inequalities in (2) of section 1, at the same interior index j. -/
def WideException (h : Nat) (q : Shape nOrd M) : Prop :=
  ∃ (j : Fin nOrd) (prev : Fin (nOrd+1)), prev.val + 1 = j.val ∧
    h ≤ (q j.succ).val - (q prev).val + 4 ∧
    ∃ e : Int, -2*(h:Int)-10*(nOrd+2) ≤ e ∧ e ≤ 10*(nOrd+2) ∧
      ((q j.castSucc).val : ZMod M) + (nOrd+1 : ZMod M)*(q j.succ).val = e

def Exceptional (h : Nat) (q : Shape nOrd M) : Prop :=
  ∃ (j : Fin nOrd) (prev : Fin (nOrd+1)), prev.val + 1 = j.val ∧
    h ≤ (q j.succ).val - (q prev).val + 3 ∧
    ∃ e : Int, -2*(h:Int)-8*(nOrd+2) ≤ e ∧ e ≤ 8*(nOrd+2) ∧
      ((q j.castSucc).val : ZMod M) + (nOrd+1 : ZMod M)*(q j.succ).val = e

/-- If both observed marks survive at different positions, the deleted source
site meets both exceptional-index tests. The target insertion lies immediately
before the surviving source mark in the target, so its signed offset is short. -/
theorem unequal_marks_exception {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (δ ε : Fin (nOrd+1) → Bool) (S : Finset (ZMod M))
    (a b x z : ZMod M) (fa : fullSites q δ a = insert x S)
    (fb : fullSites v ε b = insert z S) (fx : x ∉ S) (fz : z ∉ S)
    (ha : a ∈ S) (hb : b ∈ S) (diff : a ≠ b) : Exceptional (g+1) q := by
  have ca := anchor_candidate hq hg δ a S ha (by rw [fa]; exact subset_insert ..)
  have cb := anchor_candidate hv hg ε b S hb (by rw [fb]; exact subset_insert ..)
  have bfull : b ∈ fullSites q δ a := fa ▸ mem_insert_of_mem hb
  obtain ⟨i,_,hi⟩ := mem_image.mp bfull
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i ≠ 0 by
    rintro rfl; rw [site_mark hq] at hi; exact diff hi)
  have old := erased_previous hq hg δ a x S fa j (hi ▸ cb)
  have jpos : 0 < j.val := by
    by_contra! hj
    have hj0 : j.castSucc = 0 := Fin.ext (by simpa using hj)
    rw [hj0,site_mark hq] at old; exact fx (old ▸ ha)
  let prev : Fin (nOrd+1) := ⟨j.val-1,by omega⟩
  have ord : prev < j.castSucc := by change j.val-1 < j.val; omega
  have ord' : prev < j.succ := ord.trans Fin.castSucc_lt_succ
  have pp : site q δ a prev ∈ S := by
    have hm : site q δ a prev ∈ fullSites q δ a := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    rw [fa] at hm
    apply (mem_insert.mp hm).resolve_left
    rw [← old]; exact (site_injective hq hg δ a).ne ord.ne
  have span := (mem_markCandidates.mp cb).2 _ pp
    (by rw [← hi]; exact (site_injective hq hg δ a).ne ord'.ne)
  rw [← hi,forward_distance hq hg δ a ord'] at span
  have lengthGap : g+1 ≤ (q j.succ).val - (q prev).val + 3 := by
    have := coord_spec hq δ j.succ
    have := coord_spec hq δ prev
    have hj1 : (δ j.succ).toNat ≤ 1 := by cases δ j.succ <;> decide
    omega
  have short := candidate_near_erasure hv hg ε b z S fb ca diff
  let e : ℤ := -((a-z).val : ℤ) - bitShift δ j.castSucc -
    ((nOrd:ℤ)+1)*bitShift δ j.succ - signedMean ε + signedMean δ + bias q - bias v
  refine ⟨j,prev,by dsimp [prev]; omega,lengthGap,e,?_,?_,?_⟩
  · have h1 := (bitShift_bounds δ j.castSucc).2
    have h2 := mul_le_mul_of_nonneg_left (bitShift_bounds δ j.succ).2 (by positivity : (0:ℤ) ≤ nOrd+1)
    have h3 := (signedMean_bounds ε).2
    have h4 := (signedMean_bounds δ).1
    have := hq.shortSum; have := hv.shortSum; have := bias_nonneg q; have := bias_nonneg v
    dsimp [e]; omega
  · have h1 := (bitShift_bounds δ j.castSucc).1
    have h2 := mul_le_mul_of_nonneg_left (bitShift_bounds δ j.succ).1 (by positivity : (0:ℤ) ≤ nOrd+1)
    have h3 := (signedMean_bounds ε).1
    have h4 := (signedMean_bounds δ).2
    have := hq.shortSum; have := hv.shortSum; have := bias_nonneg q; have := bias_nonneg v
    dsimp [e]; omega
  · have m := completion_mean hq hg δ fx fa
    have n := completion_mean hv hg ε fz fb
    rw [← old,site_signed] at m
    rw [← hi,site_signed] at n
    simp only [e, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_one,
      Int.cast_natCast,ZMod.natCast_zmod_val,cast_signedMean]
    simp only [cast_bias] at m n ⊢
    linear_combination m - n

end Round4.Catalogue
