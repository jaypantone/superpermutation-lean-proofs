import Round4.PrefixDifferences
import Round4.IntervalErasure

namespace Round4.Catalogue
open Finset

private theorem both_signs {k : Nat} (U : Fin k → Int) (sumU : ∑ i, U i = 0)
    (nz : ∃ i, U i ≠ 0) : (∃ i, 0 < U i) ∧ ∃ i, U i < 0 := by
  obtain ⟨t,ht⟩ := nz
  constructor
  · by_contra! hn
    have h := single_le_sum (s := univ) (f := fun i => -U i)
      (fun i _ => neg_nonneg.mpr (hn i)) (mem_univ t)
    rw [sum_neg_distrib,sumU] at h
    have := hn t; omega
  · by_contra! hp
    have h := single_le_sum (fun i (_ : i ∈ univ) => hp i) (mem_univ t)
    rw [sumU] at h; have := hp t; omega

private theorem step_bounds (l i : Nat) : 0 ≤ step l i ∧ step l i ≤ 1 := by
  unfold step; split <;> decide

private theorem step_mono (l : Nat) {i j : Nat} (ij : i ≤ j) : step l i ≤ step l j := by
  unfold step; split_ifs <;> omega

/-- On the diagonal normal form, the last two mod-3 tests and the two
prime moments suffice. This includes the case where the mark itself is
missing. No parity test on the first ordinary site is needed here. -/
theorem residue_rigidity {nOrd p : Nat} [Fact p.Prime] (hd : 2 ≤ nOrd) (hp : nOrd+1 < p)
    (U : Fin (nOrd+1) → Int) (anchor : U 0 = 0) (sumU : ∑ i, U i = 0)
    (last : (3:ℤ) ∣ U ⟨nOrd,by omega⟩) (penult : (3:ℤ) ∣ U ⟨nOrd-1,by omega⟩)
    (m1 : (∑ i : Fin (nOrd+1), (i.val : ZMod p)*(U i : ZMod p)) = 0)
    (m2 : (∑ i : Fin (nOrd+1), (i.val : ZMod p)^2*(U i : ZMod p)) = 0)
    (miss : Fin (nOrd+1)) (p1 p2 : Prefix nOrd) (c : Int)
    (form : ∀ i, i ≠ miss → U i = c + bitShift p1.mask i - bitShift p2.mask i) :
    ∀ i, U i = 0 := by
  obtain ⟨s,sign,pat⟩ := prefix_patterns p1 p2
  let W (i : Fin (nOrd+1)) := s*U i
  have ws : ∑ i, W i = 0 := by simp [W,← mul_sum,sumU]
  have wz : W 0 = 0 := by simp [W,anchor]
  have lin (i) (ne : i ≠ miss) : W i = s*c + s*(bitShift p1.mask i - bitShift p2.mask i) := by
    dsimp [W]; rw [form i ne]; ring
  have c0 (ne : miss ≠ 0) : c=0 := by
    have eq := form 0 (Ne.symm ne); simp [anchor,bitShift] at eq; omega
  let lastI : Fin (nOrd+1) := ⟨nOrd,by omega⟩
  let penI : Fin (nOrd+1) := ⟨nOrd-1,by omega⟩
  have last3 : (3:ℤ) ∣ W lastI := dvd_mul_of_dvd_right last s
  have pen3 : (3:ℤ) ∣ W penI := dvd_mul_of_dvd_right penult s
  have zm (f : Fin (nOrd+1) → ZMod p) (h : ∑ i, f i*(U i : ZMod p) = 0) :
      ∑ i, f i*(W i : ZMod p) = 0 := by
    simp only [W,Int.cast_mul,mul_left_comm (f _) (s : ZMod p),← mul_sum,h,mul_zero]
  by_contra! bad
  obtain ⟨it,nt⟩ := bad
  have sn : s ≠ 0 := by rcases sign with h|h <;> rw [h] <;> decide
  have nw : ∃ i, W i ≠ 0 := ⟨it,mul_ne_zero sn nt⟩
  obtain ⟨⟨i,pi⟩,⟨j,nj⟩⟩ := both_signs W ws nw
  rcases pat with ⟨l,h,start,order,ends,pat⟩ | ⟨l,h,lp,hp',le,he,pat⟩
  · by_cases missing : miss = 0
    · have e := lin i (by rintro rfl; rw [missing,wz] at pi; omega)
      have f := lin j (by rintro rfl; rw [missing,wz] at nj; omega)
      rw [pat] at e f
      split_ifs at e f <;> omega
    · have vanish := interval_erasure hp start order ends miss W ws (fun a ha => by
        rw [lin a ha,c0 missing,mul_zero,zero_add,pat]) (zm _ m1) (zm _ m2)
      exact (not_lt_of_ge (vanish i).le) pi
  · have formula (a) (ha : a ≠ miss) : W a = s*c + (step l a.val + step h a.val) := by
      rw [lin a ha,pat]
    have endpos : lastI ≠ 0 := by intro eq; have := congrArg Fin.val eq; dsimp [lastI] at this; omega
    have lastForm (endKept : lastI ≠ miss) : W lastI = s*c+2 := by
      rw [formula lastI endKept]; simp [lastI,step,le,he]
    by_cases missing : miss = 0
    · have ei := formula i (by rintro rfl; rw [missing,wz] at pi; omega)
      have ej := formula j (by rintro rfl; rw [missing,wz] at nj; omega)
      have := step_bounds l i.val; have := step_bounds h i.val
      have := step_bounds l j.val; have := step_bounds h j.val
      have et := lastForm (missing ▸ endpos); omega
    · have cc := c0 missing
      by_cases gone : lastI=miss
      · have pk : penI ≠ miss := by
          rw [← gone]; intro eq; have := congrArg Fin.val eq; dsimp [penI,lastI] at this; omega
        have ep := formula penI pk; rw [cc,mul_zero,zero_add] at ep
        have := step_bounds l penI.val; have := step_bounds h penI.val
        have pz : W penI = 0 := by omega
        have every (a : Fin (nOrd+1)) (ha : a ≠ miss) : W a = 0 := by
          have av : a.val ≤ penI.val := by
            have ne : a ≠ lastI := gone ▸ ha
            have neval : a.val ≠ nOrd := fun h => ne (Fin.ext h)
            dsimp [penI]; omega
          have := step_mono l av; have := step_mono h av
          have := step_bounds l a.val; have := step_bounds h a.val
          rw [formula a ha,cc,mul_zero,zero_add]; omega
        have im : i=miss := by by_contra n; rw [every i n] at pi; omega
        have jm : j=miss := by by_contra n; rw [every j n] at nj; omega
        rw [im] at pi; rw [jm] at nj; omega
      · have et := lastForm gone; rw [cc,mul_zero,zero_add] at et; omega

end Round4.Catalogue
