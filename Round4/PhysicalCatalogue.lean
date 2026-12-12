import Round4.OneErasureCatalogue

namespace Round4.Catalogue
open Finset
variable {M nOrd g h L : Nat} [NeZero M]

/-- Direct translation of the raw gap, mesh and indexed separation tests
used in the coding argument. Additional raw tests only restrict the family. -/
theorem codingShape_of_raw_tests (q : Shape nOrd M) (sorted : StrictMono q)
    (anchor : q 0 = 0) (sum : 8*bias q ≤ nOrd)
    (largeGap : h ≤ M - (q (Fin.last nOrd)).val)
    (smallGaps : ∀ i : Fin nOrd, (q i.succ).val - (q i.castSucc).val ≤ h-29*(nOrd+2))
    (threshold : 30*(nOrd+2) ≤ h)
    (zeroSep : ∀ i j, i ≠ j → ∀ e : ℤ, |e| ≤ 6*(L:Int)+20 →
      ((q j).val : ZMod M) - (q i).val ≠ e)
    (pairSep : Separated L q)
    (mesh : 6*(nOrd+2) < L)
    (margins : ∀ i, i ≠ 0 → 7 < (q i).val % L ∧
      (q i).val % L + 7 < L ∧ (q i).val + 7 < M)
    (clean : ¬Exceptional h q) : CodingShape (h-1) L q := by
  have apart (i j) (ij : i < j) : 6*L+20 < (q j).val - (q i).val := by
    by_contra! nearby
    have le : (q i).val ≤ (q j).val := (sorted ij).le
    apply zeroSep i j ij.ne (((q j).val - (q i).val : Nat) : Int)
    · simp; exact_mod_cast nearby
    · rw [Int.cast_natCast,Nat.cast_sub le]
  refine ⟨⟨anchor,?_,?_,?_,sum⟩,⟨?_,margins,?_,mesh⟩,?_,pairSep⟩
  · intro i j ij; have := apart i j ij; omega
  · intro i
    have hm : (q i).val ≤ (q (Fin.last nOrd)).val := sorted.monotone (Fin.le_last i)
    have lim := (q (Fin.last nOrd)).isLt
    omega
  · intro i; have := smallGaps i; omega
  · intro i j ij; have := apart i j ij; omega
  · intro i iz
    have a := apart 0 i (Fin.pos_of_ne_zero iz)
    have b : (q i).val ≤ (q (Fin.last nOrd)).val := sorted.monotone (Fin.le_last i)
    omega
  · rwa [Nat.sub_add_cancel (show 1 ≤ h by omega)]

private theorem insert_extra {α : Type*} [DecidableEq α] (S A : Finset α) (sub : S ⊆ A)
    (sizes : A.card = S.card+1) : ∃ x ∉ S, A = insert x S := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (A \ S).card = 1 by rw [card_sdiff_of_subset sub,sizes]; omega)
  have hm : x ∈ A \ S := hx ▸ mem_singleton_self x
  exact ⟨x,(mem_sdiff.mp hm).2, by simpa only [hx,singleton_union] using (sdiff_union_of_subset sub).symm⟩

theorem conflict_of_overlap {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v) (hg : 0 < g)
    (p t : Prefix nOrd) (a b : ZMod M)
    (overlap : nOrd ≤ ((fullSites q p.mask a) ∩ (fullSites v t.mask b)).card) : PositionalConflict q v := by
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq overlap
  have card (u : Shape nOrd M) (hu : GapShape g u) (m : Prefix nOrd) (y : ZMod M) :
      (fullSites u m.mask y).card = nOrd+1 := by
    rw [fullSites,card_image_of_injective _ (site_injective hu hg ..),card_univ,Fintype.card_fin]
  obtain ⟨x,hx,ax⟩ := insert_extra S _ (sub.trans inter_subset_left) ((card q hq p a).trans (by rw [size]))
  obtain ⟨z,hz,bz⟩ := insert_extra S _ (sub.trans inter_subset_right) ((card v hv t b).trans (by rw [size]))
  exact ⟨p,t,S,a,b,x,z,hx,hz,ax,bz⟩

def nthPrefix (nOrd : Nat) (dir : Bool) (n : Nat) : Prefix nOrd :=
  if h : n>0 ∧ n≤nOrd then some (dir,⟨n-1,by omega⟩) else none

def sweepSites (q : Shape nOrd M) (dir : Bool) (n : Nat) (shift : ZMod M) : Finset (ZMod M) :=
  fullSites q (nthPrefix nOrd dir n).mask shift

theorem sweep_represented (q : Shape nOrd M) (dir : Bool) (n : Nat) (shift : ZMod M) :
    ∃ (p : Prefix nOrd) (mark : ZMod M), sweepSites q dir n shift = fullSites q p.mask mark :=
  ⟨_,_,rfl⟩

end Round4.Catalogue
