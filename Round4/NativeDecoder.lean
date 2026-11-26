import Round4.PrefixDifferences

namespace Round4.Catalogue
open Finset
variable {n M g : Nat} [NeZero M]

private theorem only_full_mark {q : Shape n M} (hq : GapShape g q) (hg : 0<g) (δ) (y z : ZMod M)
    (candidate : z∈markCandidates g (fullSites q δ y)) : z=y := by
  obtain ⟨mem,dist⟩ := mem_markCandidates.mp candidate
  obtain ⟨i,_,rfl⟩ := mem_image.mp mem
  by_cases zero : i=0
  · subst i; exact site_mark hq _ _
  · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero zero
    have prev : site q δ y j.castSucc∈fullSites q δ y := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have ne := (site_injective hq hg δ y).ne (ne_of_lt (show j.castSucc<j.succ from Fin.castSucc_lt_succ))
    exact False.elim ((not_lt_of_ge (dist _ prev ne)) (previous_near hq hg δ y j))

private theorem masks_of_mean (p t : Prefix n) (same : signedMean p.mask=signedMean t.mask) :
    ∀ i, bitShift p.mask i=bitShift t.mask i := by
  obtain ⟨s,sign,form⟩ := prefix_patterns p t
  let e (i : Fin (n+1)) := s*(bitShift p.mask i-bitShift t.mask i)
  have pos (i) : 0≤e i := by
    rcases form with ⟨l,h,_,_,_,eq⟩ | ⟨l,h,_,_,_,_,eq⟩
    · dsimp [e]; rw [eq]; split_ifs <;> decide
    · dsimp [e]; rw [eq]; unfold step; split_ifs <;> decide
  have sum (δ : Fin (n+1) → Bool) : ∑ i, bitShift δ i=signedMean δ := by
    simp [bitShift,signedMean,sum_sub_distrib]
  have ze : ∑ i, e i=0 := by simp [e,← mul_sum,sum_sub_distrib,sum,same]
  intro i
  have one := single_le_sum (s := univ) (f := e) (fun j _ => pos j) (mem_univ i)
  rw [ze] at one
  have eq := le_antisymm one (pos i)
  dsimp [e] at eq
  rcases sign with rfl|rfl <;> omega

/-- Full native stationary ranks decode at most one bare shape. The mark,
its translation, and both proper sweep prefixes may all be unknown. -/
theorem native_shape_unique {q v : Shape n M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0<g) (size : 2*(n+1)<M) (p t : Prefix n) (a b : ZMod M)
    (obs : fullSites q p.mask a=fullSites v t.mask b) : q=v := by
  have mb : b∈fullSites v t.mask b := mem_image.mpr ⟨0,mem_univ _,site_mark hv t.mask b⟩
  have cand := anchor_candidate hv hg t.mask b _ mb (Subset.rfl)
  rw [← obs] at cand
  obtain rfl := only_full_mark hq hg p.mask a b cand
  have total (q : Shape n M) (hq : GapShape g q) (δ) :
      ∑ z∈fullSites q δ b, z=phaseSum δ+((n:ZMod M)+1)*b := by
    rw [fullSites,sum_image (fun _ _ _ _ h => site_injective hq hg δ b h)]
    simp [site,phaseSum,sum_add_distrib,sum_sub_distrib,hq.zeroSum]
  have residue : phaseSum (M := M) p.mask=phaseSum t.mask := by
    apply add_right_cancel (b := ((n:ZMod M)+1)*b)
    rw [← total q hq,← total v hv,obs]
  have z : ((signedMean p.mask-signedMean t.mask:ℤ):ZMod M)=0 := by
    rw [Int.cast_sub,cast_signedMean,cast_signedMean,residue,sub_self]
  have small : |signedMean p.mask-signedMean t.mask|<(M:ℤ) := by
    have := signedMean_bounds p.mask; have := signedMean_bounds t.mask; rw [abs_lt]; omega
  have eq := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z) small
  have bits := masks_of_mean p t (sub_eq_zero.mp eq)
  apply shape_determined hq hv hg p.mask b
  rw [obs]; apply image_congr; intro i _
  rw [site_signed,site_signed,bits]

end Round4.Catalogue

