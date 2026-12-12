import Sweep.Hash

/-! Omitting both marks leaves a rigid shift. A coarse bin on the first
ordinary coordinate suffices to resolve the possible multiples of M. -/
namespace Sweep
open Round4.Catalogue Finset
variable {M n g L : ℕ} [NeZero M] {q v : Shape n M} {a z : ZMod M}
  {S : Finset (ZMod M)} {δ ε : Fin (n+1) → Bool}

def coarse (hd : 2 ≤ n) (q : Shape n M) := 4*n*(q (fstI hd)).val/M

omit [NeZero M] in
theorem small_shift {x y : ℕ} {u v : ℤ} (hd : 2 ≤ n) (room : 16*n < M)
    (bin : 4*n*x/M = 4*n*y/M) (tiny : -2 ≤ u ∧ u ≤ 2)
    (little : -(3*(n:ℤ)+1) ≤ v ∧ v ≤ 3*(n:ℤ)+1)
    (eq : (n : ZMod M) * (((x : ℤ)-y+u:ℤ) : ZMod M) = (v : ZMod M)) :
    -3 ≤ (x:ℤ)-y+u ∧ (x:ℤ)-y+u ≤ 3 := by
  have mp : 0 < M := by omega
  have bd : -(M:ℤ) < 4*(n:ℤ)*x - 4*n*y ∧ 4*(n:ℤ)*x - 4*n*y < M := by
    have X := Nat.mod_add_div (4*n*x) M
    have Y := Nat.mod_add_div (4*n*y) M
    rw [bin] at X
    have := Nat.mod_lt (4*n*x) mp
    have := Nat.mod_lt (4*n*y) mp
    have h : -(M:ℤ) < ↑(4*n*x : ℕ) - (↑(4*n*y : ℕ) : ℤ) ∧
        ↑(4*n*x : ℕ) - (↑(4*n*y : ℕ) : ℤ) < M := by omega
    push_cast at h; exact h
  have ub := mul_le_mul_of_nonneg_left tiny.2 (show 0 ≤ (n:ℤ) by omega)
  have lb := mul_le_mul_of_nonneg_left tiny.1 (show 0 ≤ (n:ℤ) by omega)
  have small : -(M:ℤ) < n*((x:ℤ)-y+u)-v ∧ n*((x:ℤ)-y+u)-v < M := by
    have h : 16*(n:ℤ) < M := by exact_mod_cast room
    constructor <;> linarith
  have divides : (M:ℤ) ∣ n*((x:ℤ)-y+u)-v :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,eq,sub_self])
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides (by omega)
  constructor
  · by_contra! bad
    have b := mul_le_mul_of_nonneg_left (show (x:ℤ)-y+u ≤ -4 by omega)
       (show 0 ≤ (n:ℤ) by omega)
    omega
  · by_contra! bad
    have b := mul_le_mul_of_nonneg_left (show 4 ≤ (x:ℤ)-y+u by omega)
       (show 0 ≤ (n:ℤ) by omega)
    omega

theorem shifted_subset (hq : GapShape g q) (hv : GapShape g v) (hg : 0 < g)
    (bins : Binned L q) (fa : fullSites q δ a = insert a S) (fx : a ∉ S)
    (fb : fullSites v ε z = insert z S) {s : ℤ} (hs : -3 ≤ s ∧ s ≤ 3)
    (diff : z-a = (s:ZMod M)) : Set.range (cell L q) ⊆ Set.range (cell L v) := by
  rintro _ ⟨i,rfl⟩
  by_cases iz : i = 0
  · exact ⟨0, by simp [cell,iz,hq.anchor,hv.anchor]⟩
  have seen := (retained hq hg fa fx i).mpr iz
  have mem : site q δ a i ∈ fullSites v ε z := fb ▸ mem_insert_of_mem seen
  obtain ⟨j,_,hj⟩ := mem_image.mp mem
  let e := bitShift δ i - bitShift ε j - s
  have eq : ((v j).val:ZMod M) = (q i).val + (e : ZMod M) := by
    rw [site_signed,site_signed] at hj
    simp only [e,Int.cast_sub]
    linear_combination hj - diff
  have := bitShift_bounds δ i
  have := bitShift_bounds ε j
  exact ⟨j,bin_of_small_shift (bins.margins i iz) (by dsimp [e]; omega) (by dsimp [e]; omega) eq⟩

theorem two_omitted (hd : 2 ≤ n) (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (hL : 0 < L) (room : 16*n < M)
    (bq : Binned L q) (bv : Binned L v)
    (fa : fullSites q δ 0 = insert 0 S) (fx : 0 ∉ S)
    (fb : fullSites v ε a = insert a S) (fz : a ∉ S) (same : coarse hd q = coarse hd v) :
    cell L q = cell L v := by
  let i := fstI hd
  let u := bitShift δ i - bitShift ε i
  let w := signedMean δ - signedMean ε + bias q - bias v
  let s : ℤ := (q i).val - ((v i).val:ℤ) + u
  have trans : a = (s : ZMod M) := by
    have e := first_unique hd hq hg fa fx (first_candidate hd hv hg fb fz)
    rw [site_signed,site_signed] at e
    simp only [s,u,i,Int.cast_natCast,Int.cast_sub,Int.cast_add]
    linear_combination e
  have eq : (n : ZMod M)*(s:ZMod M) = (w:ZMod M) := by
    rw [← trans]
    simp only [w,Int.cast_sub,Int.cast_add,cast_signedMean]
    linear_combination completion_mean hq hg δ fx fa - completion_mean hv hg ε fz fb
  have hs : -3 ≤ s ∧ s ≤ 3 := small_shift (u:=u) hd room same (by
    have := bitShift_bounds δ i
    have := bitShift_bounds ε i
    dsimp [u]; omega) (by
    have := signedMean_bounds δ
    have := signedMean_bounds ε
    have := hq.shortSum; have := hv.shortSum; have := bias_nonneg q; have := bias_nonneg v
    dsimp [w]; omega) eq
  apply ((cell_strict bq hL).range_inj_of_wellFoundedLT (cell_strict bv hL)).mp
  exact Set.Subset.antisymm
    (shifted_subset hq hv hg bq fa fx fb hs (by simpa using trans))
    (shifted_subset hv hq hg bv fb fz fa (s := -s) (by omega) (by simp [trans]))
end Sweep
