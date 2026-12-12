import Radius.Observed
import Round4.PhysicalDecoding

/-! Read all stationary foreign names off the background.
The endpoint M is possible when the two mobiles coincide. -/
namespace Crest
open Finset Round4.Catalogue Round4.RendererRanks CoefficientTwoPrecision Radius
open StationaryCircle StationaryUpdate
open SuperpermutationUpperBound.Transport
variable {k α' : ℕ} {α : Type} [DecidableEq α] {M d r h J : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

theorem observed_closed (J : ℕ) (ev : Even k) (div : J ∣ M) {a : Fin k → ℕ}
    (c : ℕ) (small : ∀ i, insertAfter a c i ≤ M) (hc : c ≤ k) (z : (observedSet M a c).card = k)
    {v : ZMod J} (ok : Near 4 (around J (observedSet M a c)) v) :
    Near 5 (alt J a) v := by
  obtain ⟨inj,sep⟩ := observed_bound c z
  have rot : around J (observedSet M a c) = alt J (insertAfter a c) ∨
      around J (observedSet M a c) = -alt J (insertAfter a c) := by
    have u := around_translate J ev div (insertAfter a c) small sep 0
    simp only [add_zero] at u
    exact u
  have close : Near 4 (alt J (insertAfter a c)) v := by
    rcases rot with eq|eq
    · rwa [eq] at ok
    · rw [eq] at ok; simpa only [neg_neg] using ok.opposite
  have delta := close.translate (c := ((c%2:ℕ):ℤ)) (by rw [abs_le]; omega)
  have sum : alt J (insertAfter a c) = alt J a - ↑(c%2) := by
    have rank : ord (insertAfter a c) = ord a := same_ord (monotone_after a c)
    unfold alt
    rw [rank]
    simp only [insertAfter,Nat.cast_add,apply_ite (Nat.cast : ℕ → ZMod J),Nat.cast_zero,Nat.cast_one,
      mul_add,sum_add_distrib,alt_suffix J ev inj c hc,sub_eq_add_neg]
  rw [sum,Int.cast_natCast,sub_add_cancel] at delta
  exact delta

private theorem zero_one (b : Bool) : (b.toNat:ℤ)≤1 := by cases b <;> decide

def steadyRank (y : Fin k → Fin M) (z : Fin k → ZMod M) (j : Option (Fin k))
    (i : Fin k) : ℕ :=
  ((y i).val-((univ.image y).filter (· <y i)).card) +
    (univ.filter fun l => (z l).val≤(y i).val ∧ some l≠j).card

set_option maxHeartbeats 900000 in
theorem read_static (F G : Frame α d M) (rf : RawGeometry r h F.shape) (rg : RawGeometry r h G.shape)
    (keep : α → Bool) (old : ∀ i, keep (G.bg i)=true) (active : ∀ i, keep (G.label i)=false)
    (meet : F.literal.IsRotated G.literal) (sweep : SweepMask G.phase)
    (y : Fin (d+2) → Fin M) (j : Option (Fin (d+2))) (ρ : Equiv.Perm (Fin (d+2)))
    (label : ∀ i, F.bg (y i)=G.res (ρ i)) (inj : Function.Injective y)
    (background : ∀ x, keep (F.bg x)=true ↔ x∉univ.image y)
    (resident : ∀ l, keep (F.res l)=true ↔ some l≠j)
    (hg : 0<h-1) (ev : Even (d+2)) (div : J ∣ M) :
    let z := fun l => ((F.shape l).val:ZMod M)+F.shift+(F.phase l).toNat
    let a := steadyRank y z j
    ord a=ord (fun i => (y i).val) ∧ Near 5 (alt J a) (tint J G.shape) := by
  classical
  intro z a
  let name (i : Fin (d+2)) := F.bg (y i)
  let pos (i) := F.stationary.idxOf (name i)
  let aRank (i) := erasedRank keep (name i) F.anchored
  have sit (i) : (z i).val=(F.cuts i).val := by
    dsimp only [z]; rw [← F.cuts_value,ZMod.val_natCast_of_lt (F.cuts i).isLt]
  have before (x : Fin M) : (univ.filter (fun s => s.val<x.val ∧ keep (F.bg s)=true)).card=
      x.val-((univ.image y).filter (· <x)).card := by
    have := background_prefix F keep (univ.image y) background x; omega
  have native (i) : a i=erasedRank keep (name i) F.stationary := by
    dsimp only [a,steadyRank,name]; simp_rw [sit]
    rw [F.static_stationary rf,before]
    simp_rw [resident]
  have inRow (i) : name i∈F.stationary :=
    (mem_render ..).mpr (Or.inl ⟨y i,rfl⟩)
  let g := F.gap%F.stationary.length
  let flag (i) := if pos i<g then 0 else (keep (F.label none)).toNat
  have one (i) : flag i≤1 := by dsimp [flag]; split_ifs <;> cases keep (F.label none) <;> decide
  have val (i) : aRank i=a i+flag i := by
    have e := insertion_threshold F.stationary keep (F.label none) (name i)
      (fun eq => F.mobile_absent (eq ▸ inRow i)) (inRow i) g
    rw [← native] at e; exact e
  obtain ⟨shift,displace⟩ := foreign_erased_ranks F G rg keep old active meet
  have geom (i) : (aRank i:ZMod M)=(G.shape (ρ i)).val+shift+(G.phase (ρ i)).toNat := by
    change (erasedRank keep (name i) F.anchored:ZMod M)=_; rw [show name i=G.res (ρ i) from label i]; exact displace _
  have unique : Function.Injective a := by
    intro i l same; by_contra ne
    let error : ℤ := (flag l:ℤ)-flag i+(G.phase (ρ i)).toNat-(G.phase (ρ l)).toNat
    have gi := geom i; have gl := geom l
    rw [val,Nat.cast_add] at gi gl; rw [same] at gi
    apply rg.zeroSeparated (ρ i) (ρ l) (ρ.injective.ne ne) error (by
      have := one i; have := one l; have := zero_one (G.phase (ρ i)); have := zero_one (G.phase (ρ l))
      have positive : 0≤(r:ℤ)^2 := sq_nonneg _
      dsimp [error]; rw [abs_le]; omega)
    dsimp [error]; push_cast; linear_combination gi-gl
  have order (i l) (le : pos i≤pos l) : a i≤a l := by
    rw [native,native]; exact ((List.take_sublist_take_left (l := F.stationary) le).filter keep).length_le
  obtain ⟨c,code⟩ := threshold_code a pos unique order g
  let number : Fin (d+3) := if keep (F.label none) then ⟨c.val,by have h := c.isLt; simp only [Fintype.card_fin] at h; omega⟩ else Fin.last (d+2)
  have form (i) : aRank i=a i+(if (univ.filter (fun l => a l<a i)).card<number.val then 0 else 1) := by
    rw [val]; cases h : keep (F.label none)
    · have small : (univ.filter (fun l => a l<a i)).card<d+2 := by
        have sub : univ.filter (fun l => a l<a i)⊆univ.erase i := by
          intro l hl; exact mem_erase.mpr ⟨fun eq => by subst l; exact (Nat.lt_irrefl _) (mem_filter.mp hl).2,mem_univ _⟩
        have ct := card_le_card sub; simp at ct; omega
      simp [number,flag,h,small]
    · simp [number,flag,h,code]
  obtain ⟨s,mask⟩ := sweep
  let anchor : ZMod M := shift+(G.phase 0).toNat
  have value (i) : site G.shape s.mask anchor (ρ i)=(aRank i:ZMod M) := by
    rw [site_signed,← mask,geom]; simp [bitShift,anchor]; ring
  have decode : fullSites G.shape s.mask anchor = observedSet M a number.val := by
    ext z; constructor
    · intro mem; obtain ⟨l,_,rfl⟩ := mem_image.mp mem
      obtain ⟨i,rfl⟩ := ρ.surjective l
      exact mem_image.mpr ⟨i,mem_univ _,by rw [value,form]⟩
    · intro mem; obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨ρ i,mem_univ _,by rw [value,form]⟩
  have ordered (i l) (le : (y i).val≤(y l).val) : a i≤a l := by
    rw [native,native]; dsimp only [name]; rw [F.static_stationary rf,F.static_stationary rf]
    exact Nat.add_le_add
      (card_le_card (fun t ht => mem_filter.mpr ⟨mem_univ _,
        lt_of_lt_of_le (mem_filter.mp ht).2.1 le,(mem_filter.mp ht).2.2⟩))
      (card_le_card (fun t ht => mem_filter.mpr ⟨mem_univ _,
        le_trans (mem_filter.mp ht).2.1 le,(mem_filter.mp ht).2.2⟩))
  refine ⟨same_ord (fun i l => ⟨fun h => lt_of_not_ge (fun le => h.not_ge (ordered l i le)),
    fun h => lt_of_le_of_ne (ordered i l h.le) (unique.ne (by intro e; subst l; exact h.false))⟩),?_⟩
  have rot := G.anchored_rotates.trans (meet.symm.trans F.anchored_rotates.symm)
  have size : (G.anchored.filter keep).length=M := by
    have perm := (insertLetter_perm G.stationary (G.label none) (G.gap%G.stationary.length)).filter keep
    have e := perm.length_eq
    simp only [List.filter_cons,active,Bool.false_eq_true,ite_false] at e
    change (G.anchored.filter keep).length=(G.stationary.filter keep).length at e
    rw [e]; change ((render G.bg G.res G.cuts).filter keep).length=M
    rw [delete_residents G.bg G.res G.cuts keep old (fun j => active (some j))]
    simp
  have bound (i) : insertAfter a number.val i ≤ M := by
    change a i + (if (univ.filter (fun l => a l<a i)).card<number.val then 0 else 1)≤M
    rw [←form]
    have le := ((List.take_sublist (F.anchored.idxOf (name i)) F.anchored).filter keep).length_le
    exact le.trans ((rot.perm.filter keep).length_eq.symm.trans size).le
  have card : (observedSet M a number.val).card = d+2 := by
    rw [←decode,fullSites,card_image_of_injective _ (site_injective rg.coding.gaps hg ..)]
    simp
  exact observed_closed J ev div number.val bound (by have := number.isLt; omega) card
    (decode ▸ shape_close J ev div rg.coding.gaps hg s anchor)

end Crest

