import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace Round4.Catalogue
open Finset

/-- nOrd counts the ordinary sites. There are k=nOrd+1 sites with the mark,
and the paper uses r=nOrd+2 roles. -/
abbrev Shape (nOrd M : Nat) := Fin (nOrd+1) → Fin M

/-- The integer representative of the sum of cut coordinates. -/
def bias {nOrd M : Nat} [NeZero M] (q : Shape nOrd M) : ℤ :=
  (∑ i, ((q i).val : ZMod M)).val

@[simp] theorem cast_bias {nOrd M : Nat} [NeZero M] (q : Shape nOrd M) :
    ((bias q : ℤ):ZMod M) = ∑ i, ((q i).val:ZMod M) := by simp [bias]

theorem bias_nonneg {nOrd M : Nat} [NeZero M] (q : Shape nOrd M) : 0 ≤ bias q := by unfold bias; omega

/-- The incoming gap at the anchor exceeds the threshold even after perturbing
each cut by one site. Every other bare gap stays strictly below it. -/
structure GapShape {nOrd M : Nat} [NeZero M] (g : Nat) (q : Shape nOrd M) : Prop where
  anchor : q 0 = 0
  separation : ∀ i j, i < j → (q i).val + 1 < (q j).val
  wrap : ∀ i, (q i).val + g + 1 ≤ M
  ordinary : ∀ i : Fin nOrd, (q i.succ).val + 1 < (q i.castSucc).val + g
  shortSum : 8*bias q ≤ nOrd

/-- Physical stationary site, in the coordinate system with the phased mark at y. -/
def site {nOrd M : Nat} (q : Shape nOrd M) (δ : Fin (nOrd+1) → Bool) (y : ZMod M)
    (i : Fin (nOrd+1)) : ZMod M :=
  (q i).val + (δ i).toNat - (δ 0).toNat + y

def fullSites {nOrd M : Nat} (q : Shape nOrd M) (δ : Fin (nOrd+1) → Bool) (y : ZMod M) :
    Finset (ZMod M) := univ.image (site q δ y)

def markCandidates {M : Nat} (g : Nat) (S : Finset (ZMod M)) : Finset (ZMod M) :=
  S.filter fun y => ∀ z ∈ S, z ≠ y → g ≤ (y-z).val

variable {nOrd M g : Nat} [NeZero M]

omit [NeZero M] in
theorem mem_markCandidates {S : Finset (ZMod M)} {y : ZMod M} :
    y ∈ markCandidates g S ↔ y ∈ S ∧ ∀ z ∈ S, z ≠ y → g ≤ (y-z).val := by
  simp only [markCandidates, mem_filter]

private theorem bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem site_mark {q : Shape nOrd M} (hq : GapShape g q) (δ) (y : ZMod M) :
    site q δ y 0 = y := by simp [site,hq.anchor]

def coord (q : Shape nOrd M) (δ : Fin (nOrd+1) → Bool) (i : Fin (nOrd+1)) : Nat :=
  (q i).val + (δ i).toNat - (δ 0).toNat

theorem coord_spec {q : Shape nOrd M} (hq : GapShape g q) (δ) (i : Fin (nOrd+1)) :
    coord q δ i + (δ 0).toNat = (q i).val + (δ i).toNat := by
  unfold coord
  by_cases hi : i = 0
  · subst i; omega
  · have h := hq.separation 0 i (Fin.pos_iff_ne_zero.mpr hi)
    have := bit_le (δ 0)
    omega

theorem coord_lt {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g) (δ) (i : Fin (nOrd+1)) :
    coord q δ i < M := by
  have := hq.wrap i
  have := coord_spec hq δ i
  have := bit_le (δ i)
  omega

theorem coord_strict {q : Shape nOrd M} (hq : GapShape g q) (δ) :
    StrictMono (coord q δ) := by
  intro i j hij
  have := hq.separation i j hij
  have := coord_spec hq δ i
  have := coord_spec hq δ j
  have := bit_le (δ i)
  omega

theorem site_coord {q : Shape nOrd M} (hq : GapShape g q) (δ) (y : ZMod M) (i) :
    site q δ y i = (coord q δ i : ZMod M) + y := by
  have h := congrArg (fun n : Nat => (n : ZMod M)) (coord_spec hq δ i)
  simp only [Nat.cast_add] at h
  unfold site
  linear_combination -h

theorem site_injective {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g) (δ) (y : ZMod M) :
    Function.Injective (site q δ y) := by
  intro i j hij
  rw [site_coord hq, site_coord hq] at hij
  have h := congrArg ZMod.val (add_right_cancel hij)
  rw [ZMod.val_natCast_of_lt (coord_lt hq hg δ i), ZMod.val_natCast_of_lt (coord_lt hq hg δ j)] at h
  exact (coord_strict hq δ).injective h

theorem shape_determined {q q' : Shape nOrd M} (hq : GapShape g q) (hq' : GapShape g q')
    (hg : 0 < g) (δ) (y : ZMod M) (same : fullSites q δ y = fullSites q' δ y) : q = q' := by
  have normalized (v : Shape nOrd M) (hv : GapShape g v) :
      (fullSites v δ y).image (fun z => (z-y).val) = univ.image (coord v δ) := by
    rw [fullSites, image_image]
    apply image_congr
    intro i _
    change (site v δ y i - y).val = _
    rw [site_coord hv, add_sub_cancel_right, ZMod.val_natCast_of_lt (coord_lt hv hg δ i)]
  have ranges : Set.range (coord q δ) = Set.range (coord q' δ) := by
    have h := (normalized q hq).symm.trans ((congrArg (Finset.image (fun z => (z-y).val)) same).trans (normalized q' hq'))
    simpa using congrArg (fun s : Finset Nat => (s : Set Nat)) h
  have eq := ((coord_strict hq δ).range_inj_of_wellFoundedLT (coord_strict hq' δ)).mp ranges
  funext i
  apply Fin.ext
  have := congrFun eq i
  have := coord_spec hq δ i
  have := coord_spec hq' δ i
  omega

theorem anchor_candidate {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g)
    (δ) (y : ZMod M) (S : Finset (ZMod M)) (hy : y ∈ S) (hs : S ⊆ fullSites q δ y) :
    y ∈ markCandidates g S := by
  refine mem_markCandidates.mpr ⟨hy,?_⟩
  intro z hz hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hz)
  rw [site_coord hq, show y - ((coord q δ i : ZMod M)+y) = -(coord q δ i : ZMod M) by abel]
  have hi : (coord q δ i : ZMod M) ≠ 0 := by
    intro h; apply hne; rw [site_coord hq,h,zero_add]
  rw [ZMod.neg_val, ite_eq_right hi,ZMod.val_natCast_of_lt (coord_lt hq hg δ i)]
  have := coord_spec hq δ i
  have := bit_le (δ i)
  have := hq.wrap i
  omega

theorem forward_distance {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g)
    (δ) (y : ZMod M) {i j : Fin (nOrd+1)} (ord : i < j) :
    (site q δ y j - site q δ y i).val = coord q δ j - coord q δ i := by
  rw [site_coord hq,site_coord hq,add_sub_add_right_eq_sub,
    ← Nat.cast_sub ((coord_strict hq δ ord).le),
    ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le ..) (coord_lt hq hg δ j))]

theorem previous_near {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g)
    (δ) (y : ZMod M) (j : Fin nOrd) :
    (site q δ y j.succ - site q δ y j.castSucc).val < g := by
  rw [forward_distance hq hg δ y Fin.castSucc_lt_succ]
  have := hq.ordinary j
  have := coord_spec hq δ j.succ
  have := coord_spec hq δ j.castSucc
  have := bit_le (δ j.succ)
  omega

/-- A new long incoming gap at an ordinary site identifies its erased predecessor. -/
theorem erased_previous {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g)
    (δ) (y x : ZMod M) (S : Finset (ZMod M)) (complete : fullSites q δ y = insert x S)
    (j : Fin nOrd) (candidate : site q δ y j.succ ∈ markCandidates g S) :
    site q δ y j.castSucc = x := by
  have hp : site q δ y j.castSucc ∈ fullSites q δ y := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  rw [complete] at hp
  rcases mem_insert.mp hp with he | hb
  · exact he
  · have bound := (mem_markCandidates.mp candidate).2 _ hb
      (fun he => (ne_of_lt Fin.castSucc_lt_succ) (site_injective hq hg δ y he))
    exact False.elim ((not_lt_of_ge bound) (previous_near hq hg δ y j))

/-- After deleting x, each long-gap endpoint other than the true mark
lies strictly less than g clockwise sites after x. -/
theorem candidate_near_erasure {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g)
    (δ) (y x : ZMod M) (S : Finset (ZMod M)) (complete : fullSites q δ y = insert x S)
    {z : ZMod M} (candidate : z ∈ markCandidates g S) (ordinary : z ≠ y) : (z-x).val < g := by
  have hfull : z ∈ fullSites q δ y := complete ▸ mem_insert_of_mem (mem_markCandidates.mp candidate).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hfull
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i ≠ 0 by
    intro h; exact ordinary (h ▸ site_mark hq δ y))
  rw [← erased_previous hq hg δ y x S complete j candidate]
  exact previous_near hq hg δ y j

private theorem near_unique {S : Finset (ZMod M)} {x a b : ZMod M}
    (ha : a ∈ markCandidates g S) (hb : b ∈ markCandidates g S)
    (hna : (a-x).val < g) (hnb : (b-x).val < g) : a = b := by
  have directed (u v : ZMod M) (hu : u ∈ markCandidates g S) (hv : v ∈ markCandidates g S)
      (ord : (u-x).val < (v-x).val) (near : (v-x).val < g) : False := by
    have hne : u ≠ v := by rintro rfl; omega
    have apart := (mem_markCandidates.mp hv).2 u (mem_markCandidates.mp hu).1 hne
    have id : v-u = (((v-x).val - (u-x).val : Nat) : ZMod M) := by
      rw [Nat.cast_sub ord.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
    rw [id,ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le ..) (v-x).val_lt)] at apart
    omega
  rcases lt_trichotomy (a-x).val (b-x).val with h|h|h
  · exact (directed a b ha hb h hnb).elim
  · have he := ZMod.val_injective M h; exact sub_left_inj.mp he
  · exact (directed b a hb ha h hna).elim

theorem at_most_two_marks {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g)
    (δ) (y x : ZMod M) (S : Finset (ZMod M)) (complete : fullSites q δ y = insert x S) :
    (markCandidates g S).card ≤ 2 := by
  classical
  let C := markCandidates g S
  have h : (C.erase y).card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
    obtain ⟨na,ha'⟩ := mem_erase.mp ha
    obtain ⟨nb,hb'⟩ := mem_erase.mp hb
    exact near_unique ha' hb' (candidate_near_erasure hq hg δ y x S complete ha' na)
      (candidate_near_erasure hq hg δ y x S complete hb' nb))
  by_cases hm : y ∈ C
  · have := Finset.card_erase_add_one hm; change C.card ≤ 2; omega
  · rw [Finset.erase_eq_of_notMem hm] at h
    exact h.trans (by decide)

end Round4.Catalogue
