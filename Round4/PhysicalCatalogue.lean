import Round4.OneErasureCatalogue

namespace Round4.Catalogue
open Finset
variable {M nOrd g h L : Nat} [NeZero M]

/-- Direct translation of the raw gap, mesh and indexed separation tests
used in the coding argument. Additional raw tests only restrict the family. -/
theorem codingShape_of_raw_tests (q : Shape nOrd M) (sorted : StrictMono q)
    (anchor : q 0 = 0) (sum : (∑ i, ((q i).val : ZMod M)) = 0)
    (largeGap : h ≤ M - (q (Fin.last nOrd)).val)
    (smallGaps : ∀ i : Fin nOrd, (q i.succ).val - (q i.castSucc).val ≤ h-30*(nOrd+2))
    (threshold : 30*(nOrd+2) ≤ h)
    (zeroSep : ∀ i j, i ≠ j → ∀ e : ℤ, |e| ≤ 6*(L:Int)+20 →
      ((q j).val : ZMod M) - (q i).val ≠ e)
    (pairSep : Separated L q)
    (margins : ∀ i, i ≠ 0 → 4*(nOrd+2) < (q i).val % L ∧
      (q i).val % L + 4*(nOrd+2) < L ∧ (q i).val + 4*(nOrd+2) < M)
    (clean : ¬Exceptional h q) : CodingShape (h-1) L q := by
  have apart (i j) (ij : i < j) : 6*L+20 < (q j).val - (q i).val := by
    by_contra! nearby
    have le : (q i).val ≤ (q j).val := (sorted ij).le
    apply zeroSep i j ij.ne (((q j).val - (q i).val : Nat) : Int)
    · simp; exact_mod_cast nearby
    · rw [Int.cast_natCast,Nat.cast_sub le]
  refine ⟨⟨anchor,?_,?_,?_,sum⟩,⟨?_,margins⟩,?_,pairSep⟩
  · intro i j ij; have := apart i j ij; omega
  · intro i
    have hm : (q i).val ≤ (q (Fin.last nOrd)).val := sorted.monotone (Fin.le_last i)
    have lim := (q (Fin.last nOrd)).isLt
    omega
  · intro i; have := smallGaps i; omega
  · intro i j ij; have := apart i j ij; omega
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

def sweepOrder (k : Nat) (descending : Bool) : List Nat :=
  if descending then (List.range k).reverse else List.range k

/-- Membership of the literal target in an actual prefix of a sweep. -/
theorem sweep_mem (i : Fin (nOrd+1)) (n : Nat) (dir : Bool) :
    i.val ∈ (sweepOrder (nOrd+1) dir).take n ↔ if dir then nOrd-i.val < n else i.val < n := by
  cases dir with
  | false => simp [sweepOrder,List.take_range,List.mem_range,i.isLt]
  | true =>
    simp only [sweepOrder,ite_true]
    constructor
    · intro hm
      obtain ⟨u,lt,eq⟩ := List.mem_iff_getElem.mp hm
      simp only [List.length_take,List.length_reverse,List.length_range] at lt
      simp only [List.getElem_take,List.getElem_reverse,List.getElem_range,List.length_range] at eq
      omega
    · intro h
      have bound : nOrd-i.val < ((List.range (nOrd+1)).reverse.take n).length := by
        simp only [List.length_take,List.length_reverse,List.length_range]; omega
      exact List.mem_iff_getElem.mpr ⟨nOrd-i.val,bound,by
        simp only [List.getElem_take,List.getElem_reverse,List.getElem_range,List.length_range]; omega⟩

def sweepSites (q : Shape nOrd M) (dir : Bool) (n : Nat) (shift : ZMod M) : Finset (ZMod M) :=
  univ.image fun i => ((q i).val : ZMod M) +
    (if i.val ∈ (sweepOrder (nOrd+1) dir).take n then 1 else 0) + shift

omit [NeZero M] in
theorem sweep_represented (q : Shape nOrd M) (dir : Bool) (n : Nat) (shift : ZMod M) :
    ∃ (p : Prefix nOrd) (mark : ZMod M), sweepSites q dir n shift = fullSites q p.mask mark := by
  by_cases all : nOrd+1 ≤ n
  · refine ⟨none,1+shift,?_⟩
    apply image_congr; intro i _
    have hm := (sweep_mem i n dir).mpr (by cases dir <;> simp <;> omega)
    simp only [hm,ite_true,site,Prefix.mask,Bool.toNat_false,Nat.cast_zero,add_zero,sub_zero]; abel
  · by_cases empty : n=0
    · subst n; refine ⟨none,shift,?_⟩
      apply image_congr; intro i _; simp [site,Prefix.mask]
    · let t : Fin nOrd := ⟨n-1,by omega⟩
      let p : Prefix nOrd := some (dir,t)
      refine ⟨p,shift+(p.mask 0).toNat,?_⟩
      apply image_congr; intro i _
      have eq : (i.val ∈ (sweepOrder (nOrd+1) dir).take n) ↔ p.mask i = true := by
        rw [sweep_mem]; cases dir <;> simp [p,Prefix.mask,t] <;> omega
      by_cases hm : p.mask i = true
      · simp [eq,site,hm]
      · have hf : p.mask i = false := Bool.eq_false_iff.mpr hm
        simp [eq,site,hf]

/-- Catalogue supply for actual ascending/descending sweep prefixes and
arbitrary translations. Distinct selected shapes never share k−1 stationary
sites. The same distribution gives both the marginal cap and mean supply. -/
theorem physical_catalogue (raw : Finset (Shape nOrd M)) (valid : ∀ q ∈ raw, CodingShape g L q)
    (hd : 2 ≤ nOrd) (hg : 0 < g) (hL : 0 < L) (size : (nOrd+1)*L < M)
    (room : 2*L+4 ≤ M) (odd : Odd nOrd) (pad : Nat.ModEq ((nOrd+2)*nOrd) M (nOrd+2)) :
    let Ω := (Fin (nOrd+1) → Fin M) → Fin (72*(nOrd+2)^2)
    ∃ cats : Ω → Finset (Shape nOrd M),
      (∀ w, cats w ⊆ raw) ∧
      (∀ w, ∀ q ∈ cats w, ∀ v ∈ cats w, q ≠ v → ∀ dir dir' n n' a b,
        ((sweepSites q dir n a) ∩ (sweepSites v dir' n' b)).card < nOrd) ∧
      (∀ q, 72*(nOrd+2)^2 * (univ.filter (fun w => q ∈ cats w)).card ≤ Fintype.card Ω) ∧
      raw.card * Fintype.card Ω ≤ 87*(nOrd+2)^2 * ∑ w, (cats w).card := by
  obtain ⟨cats,subset,unique,marg,avg⟩ := one_erasure_catalogue raw valid hd hg hL size room odd pad
  refine ⟨cats,subset,?_,marg,avg⟩
  intro w q hq v hv ne dir dir' n n' a b
  obtain ⟨p,y,eq⟩ := sweep_represented q dir n a
  obtain ⟨t,z,eq'⟩ := sweep_represented v dir' n' b
  rw [eq,eq']
  by_contra! overlap
  exact ne (unique w q hq v hv (conflict_of_overlap (valid q (subset w hq)).gaps
    (valid v (subset w hv)).gaps hg p t y z overlap))

end Round4.Catalogue
