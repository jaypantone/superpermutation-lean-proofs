import Round4.NamedDecoding
import Quantitative.OldCircleProjection

namespace Round4.RendererRanks
open Finset Round4.Catalogue CoefficientTwoPrecision
open OldCircleProjection
variable {α C : Type} [DecidableEq α] {M d r h h' : Nat} [NeZero M]

private theorem prefix_order (p : Prefix (d+1)) :
    ∃ dir n, ∀ i : Fin (d+2), p.mask i=decide (i.val∈(sweepOrder (d+2) dir).take n) := by
  cases p with
  | none => exact ⟨false,0,fun i => by simp [Prefix.mask]⟩
  | some p =>
    obtain ⟨dir,l⟩ := p
    refine ⟨dir,l.val+1,fun i => ?_⟩
    cases dir <;> apply decide_eq_decide.mpr <;> rw [sweep_mem] <;> simp <;> omega

omit [NeZero M] in
/-- A proper sweep with an arbitrary common phase is exactly one of the
two translated sweep sets constrained by the Section 1 catalogue. -/
theorem sweep_set (q : Shape (d+1) M) (p : Fin (d+2) → Bool) (s : SweepMask p) (a : ZMod M) :
    ∃ dir n b, univ.image (fun i => ((q i).val:ZMod M)+a+(p i).toNat)=sweepSites q dir n b := by
  obtain ⟨m,same⟩ := s; obtain ⟨dir,n,order⟩ := prefix_order m
  refine ⟨dir,n,a+(p 0).toNat-(m.mask 0).toNat,?_⟩
  apply image_congr; intro i _
  have eq := congrArg (fun x : ℤ => (x:ZMod M)) (same i)
  simp only [bitShift,Int.cast_sub,Int.cast_natCast] at eq
  have val : ((m.mask i).toNat:ZMod M)=(if i.val∈(sweepOrder (d+2) dir).take n then 1 else 0) := by
    rw [order]; split_ifs with hm <;> simp [hm]
  change _=((q i).val:ZMod M)+_+_
  rw [← val]; linear_combination eq

/-- On one active block, at least k−1 names are stationary in both
renderings. Their erased ranks coincide up to a single translation.
Section 1 thus separates *all* selected shapes on that block. -/
theorem shape_of_same_block (F G : Frame α d M) (rf : RawGeometry r h F.shape) (rg : RawGeometry r h' G.shape)
    (keep : α → Bool) (oF : ∀ i, keep (F.bg i)=true) (oG : ∀ i, keep (G.bg i)=true)
    (aF : ∀ i, keep (F.label i)=false) (aG : ∀ i, keep (G.label i)=false)
    (roles : Equiv.Perm (Option (Fin (d+2)))) (names : ∀ i, F.label i=G.label (roles i))
    (pF : SweepMask F.phase) (pG : SweepMask G.phase) (collision : F.literal.IsRotated G.literal)
    (compatible : F.shape≠G.shape → ∀ dir dir' n n' a b,
      ((sweepSites F.shape dir n a)∩(sweepSites G.shape dir' n' b)).card<d+1) : F.shape=G.shape := by
  classical
  obtain ⟨z,erased⟩ := foreign_erased_ranks F G rg keep oG aG collision
  obtain ⟨dir,n,a,current⟩ := sweep_set F.shape F.phase pF F.shift
  obtain ⟨dir',n',b,foreign⟩ := sweep_set G.shape G.phase pG z
  let I := FiniteRoles.matchedSources roles (Equiv.refl _)
  let cut (i : Fin (d+2)) : ZMod M := (F.cuts i).val
  have inject : Function.Injective cut := by
    intro i j eq; apply F.cuts_injective rf; apply Fin.ext
    simpa only [cut,ZMod.val_natCast_of_lt (F.cuts i).isLt,ZMod.val_natCast_of_lt (F.cuts j).isLt] using congrArg ZMod.val eq
  have sub : I.image cut⊆sweepSites F.shape dir n a∩sweepSites G.shape dir' n' b := by
    intro v hv; obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,match_⟩ := (mem_filter.mp hi).2
    have named : F.res i=G.res j := (names (some i)).trans (congrArg G.label match_)
    have val := erased j; rw [← named,F.native_erased_rank rf keep oF aF] at val
    rw [← current,← foreign]
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,(F.cuts_value i).symm⟩,mem_image.mpr ⟨j,mem_univ _,val.symm⟩⟩
  have count := card_le_card sub; rw [card_image_of_injective _ inject] at count
  have enough : d+2≤I.card+1 := FiniteRoles.matchedSources_card roles (Equiv.refl _)
  by_contra ne; have := compatible ne dir dir' n n' a b; omega

theorem Frame.background_projection (F : Frame α d M) (keep : α → Bool)
    (old : ∀ i, keep (F.bg i)=true) (active : ∀ l, keep (F.label l)=false) :
    (F.literal.filter keep).IsRotated ((List.finRange M).map F.bg) := by
  have p := mobile_projection F.stationary (F.label none) F.gap keep (active none)
  change (F.literal.filter keep).IsRotated ((StationaryCircle.render _ _ _).filter keep) at p
  rw [all_residents_filter F.bg F.res F.cuts keep (fun i => active (some i))] at p
  have all : (((List.finRange M).map F.bg).filter keep)=(List.finRange M).map F.bg := by
    apply List.filter_eq_self.mpr; intro v hv; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; exact old i
  rwa [all] at p

end Round4.RendererRanks

