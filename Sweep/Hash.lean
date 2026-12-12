import Sweep.Landmarks
import Round4.OneErasureCatalogue

/-! Two independent binary tests on a common gap, without a bounded-degree pruning loss.
The bin stability lemma is from Pantone's Round4.ConflictCells. -/
namespace Sweep
open Round4.Catalogue Finset
variable {M n g L : ℕ} [NeZero M] {q v : Shape n M} {a z : ZMod M}
  {S : Finset (ZMod M)} {δ ε : Fin (n+1) → Bool}

omit [NeZero M] in
theorem bin_of_small_shift {a b : Fin M} {e : ℤ} {s : Nat}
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

def gap (hd : 2 ≤ n) (q : Shape n M) : Fin M :=
  ⟨(q (sndI hd)).val - (q (fstI hd)).val, lt_of_le_of_lt (Nat.sub_le ..) (Fin.isLt _)⟩

def tag (L : ℕ) (x : Fin M) : Fin M := ⟨x.val / L, lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt⟩

theorem gap_value (hd : 2 ≤ n) (hq : GapShape g q) :
    ((gap hd q).val : ZMod M) =
      ((q (sndI hd)).val : ZMod M) - ((q (fstI hd)).val : ZMod M) := by
  have := hq.separation _ _ (indexBounds hd).2
  exact Nat.cast_sub (by omega : (q (fstI hd)).val ≤ (q (sndI hd)).val)

theorem separated_gap_at (hd : 2 ≤ n) (hq : GapShape g q) (sep : Separated L q)
    (hL : 0 < L) (i : Fin (n+1)) (ne : i ≠ 0) (localI : i=fstI hd ∨ i=sndI hd)
    (x : Fin M) (near : |(x.val:ℤ)-(q i).val|<(L:ℤ)) :
    tag L x ≠ tag L (gap hd q) := by
  intro bad
  have bins : x.val/L = (gap hd q).val/L := congrArg Fin.val bad
  let e : ℤ := (q i).val - ((gap hd q).val : ℤ)
  have he : |e| ≤ 6*(L:ℤ)+20 := by
    have u := Nat.mod_add_div x.val L
    have t := Nat.mod_add_div (gap hd q).val L
    rw [bins] at u
    have := Nat.mod_lt x.val hL
    rw [abs_lt] at near
    have := Nat.mod_lt (gap hd q).val hL
    rw [abs_le]; dsimp [e]; constructor <;> omega
  have val : ((q i).val : ZMod M) - (q 0).val -
      ((q (sndI hd)).val - (q (fstI hd)).val) = (e:ZMod M) := by
    simp only [e,Int.cast_sub,Int.cast_natCast,gap_value hd hq,hq.anchor,Fin.val_zero,Nat.cast_zero,sub_zero]
  have eq := (sep _ _ _ _ ne (indexBounds hd).2.ne' _ (Or.inr ⟨⟨rfl,Or.inr localI⟩,he⟩) val).2
  exact (indexBounds hd).1.ne eq

theorem separated_gap (hd : 2 ≤ n) (hq : GapShape g q) (sep : Separated L q)
    (hL : 0 < L) (i : Fin (n+1)) (ne : i ≠ 0) (localI : i=fstI hd ∨ i=sndI hd) :
    tag L (q i) ≠ tag L (gap hd q) := by
  exact separated_gap_at hd hq sep hL i ne localI (q i) (by simpa using hL)

theorem gap_collision (hd : 2 ≤ n) (hq : GapShape g q) (hv : GapShape g v) (hg : 0 < g)
    (bv : Binned L v)
    (fa : fullSites q δ 0 = insert 0 S) (fx : 0 ∉ S)
    (fb : fullSites v ε a = insert z S) (kept : a ∈ S) :
    tag L (gap hd q) = tag L (v (fstI hd)) ∨ tag L (gap hd q) = tag L (v (sndI hd)) := by
  obtain ⟨y,i,which,e⟩ := successor_match hd hq hv hg fa fx fb kept
  have ne : i ≠ 0 := by
    rcases which with rfl|rfl
    · exact (indexBounds hd).1.ne'
    · exact ((indexBounds hd).1.trans (indexBounds hd).2).ne'
  let shift := bitShift ε i + bitShift δ (fstI hd) - bitShift δ (sndI hd)
  have eq : ((gap hd q).val : ZMod M) = (v i).val + (shift : ZMod M) := by
    rw [site_signed] at y
    rw [site_signed,site_signed] at e
    simp only [shift,gap_value hd hq,Int.cast_add,Int.cast_sub]
    linear_combination y - e
  have same : tag L (gap hd q) = tag L (v i) := by
    have := bitShift_bounds ε i
    have := bitShift_bounds δ (fstI hd)
    have := bitShift_bounds δ (sndI hd)
    apply Fin.ext
    exact bin_of_small_shift (bv.margins i ne) (by dsimp [shift]; omega) (by dsimp [shift]; omega) eq
  rcases which with rfl|rfl
  · exact Or.inl same
  · exact Or.inr same
private theorem single_missing (hd : 2 ≤ n) (hg : 0<g) (hL : 0<L)
    (cq : CodingShape g L q) (cv : CodingShape g L v) (same : Close L q v)
    {b x : ZMod M} (fa : fullSites q δ a = insert x S) (absent : a∉S)
    (fb : fullSites v ε b = insert z S) (kept : b∈S) : False := by
  have m : a ∈ fullSites q δ a := mem_image.mpr ⟨0,mem_univ _,site_mark cq.gaps ..⟩
  rw [fa] at m
  obtain rfl := (mem_insert.mp m).resolve_right absent
  let U := S.image (· + -a)
  have zero : 0∉U := by
    intro hit; obtain ⟨x,hx,e⟩ := mem_image.mp hit
    exact absent ((add_right_cancel (e.trans (add_neg_cancel a).symm)) ▸ hx)
  have src := congrArg (Finset.image (· + -a)) fa
  have dst := congrArg (Finset.image (· + -a)) fb
  rw [full_shift,image_insert,add_neg_cancel] at src
  rw [full_shift,image_insert] at dst
  have translate : b + -a ∈ U := mem_image.mpr ⟨_,kept,rfl⟩
  rcases gap_collision hd cq.gaps cv.gaps hg cv.bins src zero dst translate with z1|z2
  · exact separated_gap_at hd cq.gaps cq.differences hL _ (indexBounds hd).1.ne' (.inl rfl)
      _ (same _) z1.symm
  · exact separated_gap_at hd cq.gaps cq.differences hL _ ((indexBounds hd).1.trans (indexBounds hd).2).ne'
      (.inr rfl) _ (same _) z2.symm

theorem alignment (hd : 2 ≤ n) (hg : 0<g) (hL : 0<L)
    (cq : CodingShape g L q) (cv : CodingShape g L v) (same : Close L q v) : Aligned q v := by
  intro δ ε S a b x z fx fz fa fb
  by_cases h : a=b
  · exact Or.inl h
  by_cases ha : a∈S
  · by_cases hb : b∈S
    · exact False.elim (cq.clean (unequal_marks_exception cq.gaps cv.gaps hg _ _ _ _ _ _ _ fa fb fx fz ha hb h))
    · exact False.elim (single_missing hd hg hL cv cq same.symm fb hb fa ha)
  by_cases hb : b∈S
  · exact False.elim (single_missing hd hg hL cq cv same fa ha fb hb)
  exact Or.inr ⟨ha,hb⟩

end Sweep
