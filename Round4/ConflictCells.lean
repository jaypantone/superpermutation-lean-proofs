import Round4.ExceptionalErasure

namespace Round4.Catalogue
open Finset
variable {M nOrd g L : Nat} [NeZero M]

/-- Including the zero slot adds the same leading zero bin to every cell. -/
def cell (L : Nat) (q : Shape nOrd M) (i : Fin (nOrd+1)) := (q i).val / L

structure Binned (L : Nat) (q : Shape nOrd M) : Prop where
  spaced : ∀ i j, i < j → (q i).val + L ≤ (q j).val
  margins : ∀ i, i ≠ 0 → 7 < (q i).val % L ∧
    (q i).val % L + 7 < L ∧ (q i).val + 7 < M
  ends : ∀ i, i ≠ 0 → 3*(nOrd+2) < (q i).val ∧ (q i).val + 3*(nOrd+2) < M
  mesh : 6*(nOrd+2) < L

def Close (L : ℕ) (q v : Shape nOrd M) : Prop :=
  ∀ i, |((v i).val:ℤ) - (q i).val| < (L:ℤ)

omit [NeZero M] in
theorem Close.symm {q v : Shape nOrd M} (h : Close L q v) : Close L v q :=
  fun i => by rw [abs_sub_comm]; exact h i

omit [NeZero M] in
theorem close_of_bins {q v : Shape nOrd M} (hL : 0<L) (bins : cell L q = cell L v) :
    Close L q v := by
  intro i
  have eq : (q i).val/L = (v i).val/L := congrFun bins i
  have s := Nat.mod_add_div (q i).val L
  have t := Nat.mod_add_div (v i).val L
  rw [← eq] at t
  have := Nat.mod_lt (q i).val hL
  have := Nat.mod_lt (v i).val hL
  rw [abs_lt]; omega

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
private theorem near_of_step {a b : Fin M} {e : ℤ} {s : Nat}
    (inside : s < a.val ∧ a.val+s < M)
    (lo : -(s:ℤ) ≤ e) (hi : e ≤ s) (eq : (b.val : ZMod M) = a.val + (e : ZMod M)) :
    |(b.val:ℤ)-a.val| ≤ s := by
  let n := ((a.val:ℤ)+e).toNat
  have nn : (n:ℤ) = (a.val:ℤ)+e := by apply Int.toNat_of_nonneg; omega
  have hn : n < M := by omega
  have he : (b.val:ZMod M) = (n:ZMod M) := by
    have hc := congrArg (fun z : ℤ => (z:ZMod M)) nn
    simp only [Int.cast_natCast,Int.cast_add] at hc
    exact eq.trans hc.symm
  have val := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt b.isLt,ZMod.val_natCast_of_lt hn] at val
  rw [abs_le]; omega

/-- Match each bare source site to a site in the same target bin. At the
unobserved pair the signed difference of the two means replaces direct matching. -/
private theorem cell_subset {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (bins : Binned L q) (δ ε : Fin (nOrd+1) → Bool) (S : Finset (ZMod M))
    (a x z : ZMod M) (fa : fullSites q δ a = insert x S) (fb : fullSites v ε a = insert z S)
    (fx : x ∉ S) (fz : z ∉ S) :
    ∀ i, ∃ j, |((v j).val:ℤ) - (q i).val| ≤ (3*((nOrd:ℤ)+2)) := by
  intro i
  by_cases iz : i = 0
  · exact ⟨0, by rw [iz,hq.anchor,hv.anchor,sub_self,abs_zero]; positivity⟩
  have src : site q δ a i ∈ insert x S := fa ▸ mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have findSite (i : Fin (nOrd+1)) (j : Fin (nOrd+1)) (diff : ℤ)
      (lo : -(3*((nOrd:ℤ)+1)) ≤ diff) (hi : diff ≤ 3*((nOrd:ℤ)+1))
      (hsite : site v ε a j = site q δ a i + (diff:ZMod M)) (nonzero : i ≠ 0) :
      |((v j).val:ℤ) - (q i).val| ≤ 3*((nOrd:ℤ)+2) := by
    let e := bitShift δ i - bitShift ε j + diff
    have he : ((v j).val:ZMod M) = (q i).val + (e : ZMod M) := by
      rw [site_signed,site_signed] at hsite
      simp only [e,Int.cast_add,Int.cast_sub]
      linear_combination hsite
    have h1 := bitShift_bounds δ i
    have h2 := bitShift_bounds ε j
    have h := near_of_step (bins.ends i nonzero) (e:=e) (b:=v j) (by dsimp [e]; omega) (by dsimp [e]; omega) he
    simpa using h
  rcases mem_insert.mp src with er | keep
  · have hzmem : z ∈ fullSites v ε a := by rw [fb]; exact mem_insert_self .. 
    obtain ⟨j,_,hj⟩ := mem_image.mp hzmem
    let diff := signedMean ε - signedMean δ + bias v - bias q
    have := hq.shortSum; have := hv.shortSum; have := bias_nonneg q; have := bias_nonneg v
    have da := signedMean_bounds δ
    have db := signedMean_bounds ε
    refine ⟨j,findSite i j diff (by dsimp [diff]; omega) (by dsimp [diff]; omega) ?_ iz⟩
    rw [er,hj]
    simp only [diff,Int.cast_sub,Int.cast_add,cast_signedMean]
    linear_combination completion_mean hv hg ε fz fb - completion_mean hq hg δ fx fa
  · have hzmem : site q δ a i ∈ fullSites v ε a := fb ▸ mem_insert_of_mem keep
    obtain ⟨j,_,hj⟩ := mem_image.mp hzmem
    exact ⟨j,findSite i j 0 (by omega) (by omega) (by simpa using hj) iz⟩

theorem equal_marks_same_cell {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (hL : 0 < L) (bq : Binned L q) (bv : Binned L v)
    (δ ε : Fin (nOrd+1) → Bool) (S : Finset (ZMod M)) (a x z : ZMod M)
    (fa : fullSites q δ a = insert x S) (fb : fullSites v ε a = insert z S)
    (fx : x ∉ S) (fz : z ∉ S) : Close L q v := by
  choose f hf using cell_subset hq hv hg bq δ ε S a x z fa fb fx fz
  have gap := bq.mesh
  have asc : StrictMono f := by
    intro i j ij
    have h := bq.spaced i j ij
    have u := abs_le.mp (hf i)
    have w := abs_le.mp (hf j)
    by_contra! wrong
    have b : (v (f j)).val ≤ (v (f i)).val := by
      rcases eq_or_lt_of_le wrong with eq | lt
      · rw [eq]
      · have := bv.spaced _ _ lt; omega
    omega
  have surj := Finite.surjective_of_injective asc.injective
  have fix : f=id := (asc.range_inj_of_wellFoundedLT strictMono_id).mp (by
    rw [Set.range_eq_univ.mpr surj,Set.range_id])
  intro i
  have h := hf i; rw [fix,id] at h
  omega

end Round4.Catalogue
