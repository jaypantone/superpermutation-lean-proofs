import Round4.ConflictGraph

/-! The first two surviving sites suffice for aligning cuts in different cells. -/
namespace Sweep
open Round4.Catalogue Finset
variable {M n g L : ℕ} [NeZero M] {q v : Shape n M} {a z : ZMod M}
  {S : Finset (ZMod M)} {δ ε : Fin (n+1) → Bool}

def fstI (hd : 2 ≤ n) : Fin (n+1) := ⟨1,by omega⟩
def sndI (hd : 2 ≤ n) : Fin (n+1) := ⟨2,by omega⟩

theorem indexBounds (hd : 2 ≤ n) : (0 : Fin (n+1)) < fstI hd ∧ fstI hd < sndI hd := by
  simp [fstI,sndI,Fin.lt_def]

theorem retained (hq : GapShape g q) (hg : 0 < g)
    (fa : fullSites q δ a = insert a S) (fx : a ∉ S) (i : Fin (n+1)) :
    site q δ a i ∈ S ↔ i ≠ 0 := by
  refine ⟨fun h e => fx (by simpa [e,site_mark hq] using h), fun ne => ?_⟩
  have mem : site q δ a i ∈ fullSites q δ a := mem_image.mpr ⟨_,mem_univ _,rfl⟩
  rw [fa] at mem
  exact (mem_insert.mp mem).resolve_left (fun h => ne (site_injective hq hg δ a
    (h.trans (site_mark hq δ a).symm)))

theorem first_candidate (hd : 2 ≤ n) (hq : GapShape g q) (hg : 0 < g)
    (fa : fullSites q δ a = insert a S) (fx : a ∉ S) :
    site q δ a (fstI hd) ∈ markCandidates g S := by
  refine mem_markCandidates.mpr ⟨(retained hq hg fa fx _).mpr (indexBounds hd).1.ne',?_⟩
  intro y hy ne
  have h : y ∈ fullSites q δ a := fa ▸ mem_insert_of_mem hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  have ip := Fin.pos_iff_ne_zero.mpr ((retained hq hg fa fx i).mp hy)
  have ni : i ≠ fstI hd := fun e => ne (by rw [e])
  have gt : fstI hd < i := by
    have : i.val ≠ 1 := fun e => ni (Fin.ext e)
    simp only [Fin.lt_def,fstI,Fin.val_zero] at ip ⊢
    omega
  rw [← neg_sub,ZMod.neg_val,ite_eq_right (sub_ne_zero.mpr ne),forward_distance hq hg δ a gt]
  have := hq.wrap i
  have := coord_spec hq δ i
  have : (δ i).toNat ≤ 1 := by cases δ i <;> decide
  omega

theorem first_unique (hd : 2 ≤ n) (hq : GapShape g q) (hg : 0 < g)
    (fa : fullSites q δ a = insert a S) (fx : a ∉ S)
    (cand : z ∈ markCandidates g S) : z = site q δ a (fstI hd) := by
  have h : z ∈ fullSites q δ a := fa ▸ mem_insert_of_mem (mem_markCandidates.mp cand).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero ((retained hq hg fa fx i).mp
    (mem_markCandidates.mp cand).1)
  have e := erased_previous hq hg δ a a S fa j cand
  have t := site_injective hq hg δ a (e.trans (site_mark hq δ a).symm)
  have j0 : j.succ = fstI hd := by
    have k := congrArg Fin.val t
    simp only [Fin.val_castSucc,Fin.val_zero] at k
    apply Fin.ext; simp [fstI,k]
  rw [j0]

theorem next_min (hd : 2 ≤ n) (hq : GapShape g q) (hg : 0 < g)
    (fa : fullSites q δ a = insert a S) (fx : a ∉ S)
    (hz : z ∈ S) (hne : z ≠ site q δ a (fstI hd)) :
    (site q δ a (sndI hd) - site q δ a (fstI hd)).val ≤ (z - site q δ a (fstI hd)).val := by
  have h : z ∈ fullSites q δ a := fa ▸ mem_insert_of_mem hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  have ip := Fin.pos_iff_ne_zero.mpr ((retained hq hg fa fx i).mp hz)
  have ni : i.val ≠ 1 := fun e => hne (by rw [show i = fstI hd from Fin.ext e])
  have gt : sndI hd ≤ i := by
    simp only [Fin.lt_def,Fin.le_def,Fin.val_zero,sndI] at ip ⊢
    omega
  rw [forward_distance hq hg δ a (indexBounds hd).2,
    forward_distance hq hg δ a ((indexBounds hd).2.trans_le gt)]
  exact Nat.sub_le_sub_right ((coord_strict hq δ).monotone gt) _

theorem successor_match (hd : 2 ≤ n) (hq : GapShape g q) (hv : GapShape g v) (hg : 0 < g)
    (fa : fullSites q δ 0 = insert 0 S) (fx : 0 ∉ S)
    (fb : fullSites v ε a = insert z S) (kept : a ∈ S) :
    a = site q δ 0 (fstI hd) ∧
    ∃ i, (i = fstI hd ∨ i = sndI hd) ∧ site v ε a i = site q δ 0 (sndI hd) := by
  have y := first_unique hd hq hg fa fx (anchor_candidate hv hg ε a S kept
    (by rw [fb]; exact subset_insert ..))
  refine ⟨y,?_⟩
  obtain ⟨lo,order⟩ := indexBounds hd
  have seen := (retained hq hg fa fx (sndI hd)).mpr (lo.trans order).ne'
  have mem : site q δ 0 (sndI hd) ∈ fullSites v ε a := fb ▸ mem_insert_of_mem seen
  obtain ⟨i,_,e⟩ := mem_image.mp mem
  refine ⟨i,?_,e⟩
  have nz : i ≠ 0 := by
    intro h
    rw [h,site_mark hv,y] at e
    exact order.ne (site_injective hq hg δ 0 e)
  by_contra! bad
  have gt : sndI hd < i := by
    have h : i.val ≠ 0 := fun h => nz (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => bad.1 (Fin.ext h)
    have h2 : i.val ≠ 2 := fun h => bad.2 (Fin.ext h)
    simp only [Fin.lt_def,sndI]; omega
  have gone (j) (pos : 0 < j) (lt : j < i) : site v ε a j = z := by
    have m : site v ε a j ∈ fullSites v ε a := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    rw [fb] at m
    apply (mem_insert.mp m).resolve_right
    intro hj
    have ne : site v ε a j ≠ site q δ 0 (fstI hd) := by
      rw [← y]
      exact fun h => pos.ne' (site_injective hv hg ε a (h.trans (site_mark hv ε a).symm))
    have low := next_min hd hq hg fa fx hj ne
    have u := forward_distance hv hg ε a (pos.trans lt)
    have vj := forward_distance hv hg ε a pos
    rw [site_mark hv] at u vj
    rw [← y,← e,u,vj] at low
    have := coord_strict hv ε lt
    have := coord_strict hv ε pos
    omega
  exact order.ne (site_injective hv hg ε a
    ((gone _ lo (order.trans gt)).trans (gone _ (lo.trans order) gt).symm))
end Sweep
