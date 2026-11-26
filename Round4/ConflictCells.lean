import Round4.ExceptionalErasure

namespace Round4.Catalogue
open Finset
variable {M nOrd g L : Nat} [NeZero M]

/-- Including the zero slot adds the same leading zero bin to every cell. -/
def cell (L : Nat) (q : Shape nOrd M) (i : Fin (nOrd+1)) := (q i).val / L

structure Binned (L : Nat) (q : Shape nOrd M) : Prop where
  spaced : ∀ i j, i < j → (q i).val + L ≤ (q j).val
  margins : ∀ i, i ≠ 0 → 4*(nOrd+2) < (q i).val % L ∧
    (q i).val % L + 4*(nOrd+2) < L ∧ (q i).val + 4*(nOrd+2) < M

omit [NeZero M] in
theorem cell_strict {q : Shape nOrd M} (hb : Binned L q) (hL : 0 < L) : StrictMono (cell L q) := by
  intro i j hij
  change (q i).val / L + 1 ≤ (q j).val / L
  apply (Nat.le_div_iff_mul_le hL).mpr
  rw [Nat.add_mul,Nat.one_mul]
  have hh := Nat.div_mul_le_self (q i).val L
  have := hb.spaced i j hij
  omega

omit [NeZero M] in
private theorem bin_of_small_shift {a b : Fin M} {e : ℤ} {s : Nat}
    (inside : s < a.val%L ∧ a.val%L+s < L ∧ a.val+s < M)
    (lo : -(s:ℤ) ≤ e) (hi : e ≤ s) (eq : (b.val : ZMod M) = a.val + (e : ZMod M)) :
    b.val/L = a.val/L := by
  obtain ⟨left,right,wrap⟩ := inside
  have parts : a.val%L + a.val/L*L = a.val := by
    simpa [Nat.mul_comm] using Nat.mod_add_div a.val L
  let n := ((a.val:ℤ)+e).toNat
  have nn : (n:ℤ) = (a.val:ℤ)+e := by
    apply Int.toNat_of_nonneg
    have := Nat.mod_le a.val L; omega
  have hn : n < M := by omega
  have he : (b.val:ZMod M) = (n:ZMod M) := by
    have hc := congrArg (fun z : ℤ => (z:ZMod M)) nn
    simp only [Int.cast_natCast,Int.cast_add] at hc
    exact eq.trans hc.symm
  have val := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt b.isLt,ZMod.val_natCast_of_lt hn] at val
  rw [val]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul,Nat.one_mul]; omega

/-- Match each bare source site to a site in the same target bin. At the
unobserved pair the signed difference of the two means replaces direct matching. -/
private theorem cell_subset {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (bins : Binned L q) (δ ε : Fin (nOrd+1) → Bool) (S : Finset (ZMod M))
    (a x z : ZMod M) (fa : fullSites q δ a = insert x S) (fb : fullSites v ε a = insert z S)
    (fx : x ∉ S) (fz : z ∉ S) :
    Set.range (cell L q) ⊆ Set.range (cell L v) := by
  rintro _ ⟨i,rfl⟩
  by_cases iz : i = 0
  · exact ⟨0, by simp [cell,iz,hq.anchor,hv.anchor]⟩
  have src : site q δ a i ∈ insert x S := fa ▸ mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have findSite (i : Fin (nOrd+1)) (j : Fin (nOrd+1)) (diff : ℤ)
      (lo : -(2*((nOrd:ℤ)+1)) ≤ diff) (hi : diff ≤ 2*((nOrd:ℤ)+1))
      (hsite : site v ε a j = site q δ a i + (diff:ZMod M)) (nonzero : i ≠ 0) :
      cell L v j = cell L q i := by
    let e := bitShift δ i - bitShift ε j + diff
    have he : ((v j).val:ZMod M) = (q i).val + (e : ZMod M) := by
      rw [site_signed,site_signed] at hsite
      simp only [e,Int.cast_add,Int.cast_sub]
      linear_combination hsite
    have h1 := bitShift_bounds δ i
    have h2 := bitShift_bounds ε j
    apply bin_of_small_shift (bins.margins i nonzero) _ _ he <;> dsimp [e] <;> omega
  rcases mem_insert.mp src with er | keep
  · have hzmem : z ∈ fullSites v ε a := by rw [fb]; exact mem_insert_self .. 
    obtain ⟨j,_,hj⟩ := mem_image.mp hzmem
    let diff := signedMean ε - signedMean δ
    have da := signedMean_bounds δ
    have db := signedMean_bounds ε
    refine ⟨j,findSite i j diff (by dsimp [diff]; omega) (by dsimp [diff]; omega) ?_ iz⟩
    rw [er,hj]
    simp only [diff,Int.cast_sub,cast_signedMean]
    linear_combination completion_mean hv hg ε fz fb - completion_mean hq hg δ fx fa
  · have hzmem : site q δ a i ∈ fullSites v ε a := fb ▸ mem_insert_of_mem keep
    obtain ⟨j,_,hj⟩ := mem_image.mp hzmem
    exact ⟨j,findSite i j 0 (by omega) (by omega) (by simpa using hj) iz⟩

theorem equal_marks_same_cell {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (hL : 0 < L) (bq : Binned L q) (bv : Binned L v)
    (δ ε : Fin (nOrd+1) → Bool) (S : Finset (ZMod M)) (a x z : ZMod M)
    (fa : fullSites q δ a = insert x S) (fb : fullSites v ε a = insert z S)
    (fx : x ∉ S) (fz : z ∉ S) : cell L q = cell L v := by
  apply ((cell_strict bq hL).range_inj_of_wellFoundedLT (cell_strict bv hL)).mp
  exact Set.Subset.antisymm (cell_subset hq hv hg bq δ ε S a x z fa fb fx fz)
    (cell_subset hv hq hg bv ε δ S a z x fb fa fz fx)

end Round4.Catalogue
