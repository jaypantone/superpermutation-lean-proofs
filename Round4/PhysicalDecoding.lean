import Round4.SingleTimeLists

namespace Round4.RendererRanks
open Finset Round4.Catalogue CoefficientTwoPrecision
open StationaryCircle StationaryUpdate
open SuperpermutationUpperBound.Transport
variable {α : Type} [DecidableEq α] {M d r h h' : Nat} [NeZero M]

/-- A proper physical sweep, allowing a common phase on all coordinates.
This includes both the empty and the full sweep at their common boundary. -/
def SweepMask (p : Fin (d+2) → Bool) : Prop :=
  ∃ s : Prefix (d+1), ∀ i, bitShift p i=bitShift s.mask i

private theorem zero_one (b : Bool) : (b.toNat:ℤ)≤1 := by cases b <;> decide

/-- Each literal stationary collision with a foreign proper sweep has
a decoding in the exact-time list. The code for the current mobile is
one insertion threshold on the already determined stationary ranks. -/
theorem physical_decoding (F G : Frame α d M) (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (keep : α → Bool) (old : ∀ i, keep (G.bg i)=true) (active : ∀ i, keep (G.label i)=false)
    (meet : F.literal.IsRotated G.literal) (sweep : SweepMask G.phase)
    (y : Fin (d+2) → Fin M) (j u : Fin (d+2)) (ρ : Equiv.Perm (Fin (d+2)))
    (label : ∀ i, (if i=u then F.res j else F.bg (y i))=G.res (ρ i))
    (background : ∀ x, keep (F.bg x)=true ↔ x∉univ.image y)
    (resident : ∀ l, keep (F.res l)=true ↔ l≠j) :
    SingleTime F.shape F.shift j u y G.shape := by
  classical
  let name (i : Fin (d+2)) := if i=u then F.res j else F.bg (y i)
  let pos (i) := F.stationary.idxOf (name i)
  let rank := frozenRank F.shape F.shift j u y F.phase
  let aRank (i) := erasedRank keep (name i) F.anchored
  have sit (i) : nextSite (((F.shape i).val:ZMod M)+F.shift) (F.phase i)=(F.cuts i).val := by
    unfold nextSite; rw [← F.cuts_value,ZMod.val_natCast_of_lt (F.cuts i).isLt]
  have before (x : Fin M) : (univ.filter (fun s => s.val<x.val ∧ keep (F.bg s)=true)).card=
      x.val-((univ.image y).filter (· <x)).card := by
    have := background_prefix F keep (univ.image y) background x; omega
  have native (i) : rank i=erasedRank keep (name i) F.stationary := by
    dsimp only [rank,frozenRank,name]; simp_rw [sit]
    by_cases h : i=u
    · simp only [ite_eq_left h]
      rw [F.resident_stationary rf,before]; congr 1; congr 1; ext l
      simp only [mem_filter,mem_univ,true_and,resident]; exact and_comm
    · simp only [ite_eq_right h]; rw [F.static_stationary rf,before]; congr 1; congr 1; ext l
      simp only [mem_filter,mem_univ,true_and,resident]; exact and_comm
  have inRow (i) : name i∈F.stationary := by
    by_cases h : i=u
    · exact (mem_render ..).mpr (Or.inr ⟨j,by simp [name,h]⟩)
    · exact (mem_render ..).mpr (Or.inl ⟨y i,by simp [name,h]⟩)
  let g := F.gap%F.stationary.length
  let flag (i) := if pos i<g then 0 else (keep (F.label none)).toNat
  have one (i) : flag i≤1 := by dsimp [flag]; split_ifs <;> cases keep (F.label none) <;> decide
  have val (i) : aRank i=rank i+flag i := by
    have e := insertion_threshold F.stationary keep (F.label none) (name i)
      (fun eq => F.mobile_absent (eq ▸ inRow i)) (inRow i) g
    rw [← native] at e; exact e
  obtain ⟨shift,displace⟩ := foreign_erased_ranks F G rg keep old active meet
  have geom (i) : (aRank i:ZMod M)=(G.shape (ρ i)).val+shift+(G.phase (ρ i)).toNat := by
    change (erasedRank keep (name i) F.anchored:ZMod M)=_; rw [show name i=G.res (ρ i) from label i]; exact displace _
  have unique : Function.Injective rank := by
    intro i l same; by_contra ne
    let error : ℤ := (flag l:ℤ)-flag i+(G.phase (ρ i)).toNat-(G.phase (ρ l)).toNat
    have gi := geom i; have gl := geom l
    rw [val,Nat.cast_add] at gi gl; rw [same] at gi
    apply rg.zeroSeparated (ρ i) (ρ l) (ρ.injective.ne ne) error (by
      have := one i; have := one l; have := zero_one (G.phase (ρ i)); have := zero_one (G.phase (ρ l))
      have positive : 0≤(r:ℤ)^2 := sq_nonneg _
      dsimp [error]; rw [abs_le]; omega)
    dsimp [error]; push_cast; linear_combination gi-gl
  have order (i l) (le : pos i≤pos l) : rank i≤rank l := by
    rw [native,native]; exact ((List.take_sublist_take_left (l := F.stationary) le).filter keep).length_le
  obtain ⟨c,code⟩ := threshold_code rank pos unique order g
  let number : Fin (d+3) := if keep (F.label none) then ⟨c.val,by have h := c.isLt; simp only [Fintype.card_fin] at h; omega⟩ else Fin.last (d+2)
  have form (i) : aRank i=rank i+(if (univ.filter (fun l => rank l<rank i)).card<number.val then 0 else 1) := by
    rw [val]; cases h : keep (F.label none)
    · have small : (univ.filter (fun l => rank l<rank i)).card<d+2 := by
        have sub : univ.filter (fun l => rank l<rank i)⊆univ.erase i := by
          intro l hl; exact mem_erase.mpr ⟨fun eq => by subst l; exact (Nat.lt_irrefl _) (mem_filter.mp hl).2,mem_univ _⟩
        have ct := card_le_card sub; simp at ct; omega
      simp [number,flag,h,small]
    · simp [number,flag,h,code]
  obtain ⟨s,mask⟩ := sweep
  let anchor : ZMod M := shift+(G.phase 0).toNat
  have value (i) : site G.shape s.mask anchor (ρ i)=(aRank i:ZMod M) := by
    rw [site_signed,← mask,geom]; simp [bitShift,anchor]; ring
  refine ⟨F.phase,number,s,anchor,?_⟩
  ext z; constructor
  · intro mem; obtain ⟨l,_,rfl⟩ := mem_image.mp mem
    obtain ⟨i,rfl⟩ := ρ.surjective l
    exact mem_image.mpr ⟨i,mem_univ _,by rw [value,form]⟩
  · intro mem; obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨ρ i,mem_univ _,by rw [value,form]⟩

end Round4.RendererRanks

