import Sweep.Landmarks

namespace Round4.Catalogue
open Finset
variable {nOrd M g L : Nat} [NeZero M]

def displacement (q v : Shape nOrd M) (i : Fin (nOrd+1)) : Int :=
  ((v i).val : Int) - (q i).val

/-- The long guard band applies only to comparisons on at most two nonzero indices. -/
def Separated (L : Nat) (q : Shape nOrd M) : Prop :=
  ∀ i l j o, i ≠ l → j ≠ o → ∀ e : ℤ, False ∨ ((l = 0 ∧ (o = 0 ∨ i=o ∨ i=j)) ∧ |e| ≤ 6*(L:Int)+20) →
    (((q i).val : ZMod M) - (q l).val) - ((q j).val - (q o).val) = e → i = j ∧ l = o

omit [NeZero M] in
theorem displacement_small {q v : Shape nOrd M} (hL : 0 < L) (same : Close L q v)
    (i : Fin (nOrd+1)) : |displacement q v i| < L := by
  exact same i

omit [NeZero M] in
private theorem small_cast_inj {x : Int} (zero : (x : ZMod M) = 0) (short : |x| < M) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero) short

theorem displacement_sum {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hL : 0 < L) (size : (nOrd+1)*L + nOrd < M) (same : Close L q v) :
    |∑ i, displacement q v i| ≤ (nOrd:ℤ) := by
  have near : |bias v - bias q| ≤ (nOrd:ℤ) := by
    have := hq.shortSum; have := hv.shortSum; have := bias_nonneg q; have := bias_nonneg v
    rw [abs_le]; omega
  suffices s : ∑ i, displacement q v i - (bias v-bias q) = 0 by
    rw [sub_eq_zero.mp s]; exact near
  apply small_cast_inj (M := M)
  · simp [displacement,sum_sub_distrib]
  · have hl := sum_le_sum (s := (univ : Finset (Fin (nOrd+1)))) (fun i _ =>
      ((abs_lt.mp (displacement_small hL same i)).1.le))
    have hr := sum_le_sum (s := (univ : Finset (Fin (nOrd+1)))) (fun i _ =>
      ((abs_lt.mp (displacement_small hL same i)).2.le))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_neg] at hl hr
    have n : ((nOrd:ℤ)+1)*L + nOrd < M := by exact_mod_cast size
    rw [abs_le] at near
    rw [abs_lt]; omega

def Aligned (q v : Shape nOrd M) : Prop :=
  ∀ (δ ε : Fin (nOrd+1) → Bool) (S : Finset (ZMod M)) (a b x z : ZMod M),
    x ∉ S → z ∉ S → fullSites q δ a = insert x S → fullSites v ε b = insert z S →
    (a=b ∨ a ∉ S ∧ b ∉ S)

/-- An actual within-cell erasure has a single omitted diagonal. On all
surviving indices the integer displacement has one common translation and
the difference of the two real prefix masks. The full integer sum is small. -/
theorem diagonal_form {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (hL : 0 < L) (hd : 2 ≤ nOrd) (size : (nOrd+1)*L + nOrd < M)
    (room : 2*L+4 ≤ M) (same : Close L q v) (sep : Separated L q)
    (aligned : Aligned q v) (conflict : PositionalConflict q v) :
    |∑ i, displacement q v i| ≤ (nOrd:ℤ) ∧ ∃ (miss : Fin (nOrd+1)) (p t : Prefix nOrd) (c : ℤ),
      ∀ i, i ≠ miss → displacement q v i = c + bitShift p.mask i - bitShift t.mask i := by
  refine ⟨displacement_sum hq hv hL size same,?_⟩
  obtain ⟨p,t,S,a,b,x,z,fx,fz,fa,fb⟩ := conflict
  have xfull : x ∈ fullSites q p.mask a := fa ▸ mem_insert_self ..
  obtain ⟨miss,_,hmiss⟩ := mem_image.mp xfull
  have card : S.card = nOrd := by
    have eq := congrArg Finset.card fa
    rw [card_insert_of_notMem fx,fullSites,card_image_of_injective _ (site_injective hq hg ..)] at eq
    simp at eq; omega
  have sourceSite (i : Fin (nOrd+1)) (hi : i ≠ miss) : site q p.mask a i ∈ S := by
    have f : site q p.mask a i ∈ fullSites q p.mask a := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    rw [fa] at f
    exact (mem_insert.mp f).resolve_left (by rw [← hmiss]; exact (site_injective hq hg ..).ne hi)
  have liftSite (u : ZMod M) (hu : u ∈ S) :
      ∃ i j, site q p.mask a i = u ∧ site v t.mask b j = u := by
    have h1 : u ∈ fullSites q p.mask a := fa ▸ mem_insert_of_mem hu
    have h2 : u ∈ fullSites v t.mask b := fb ▸ mem_insert_of_mem hu
    obtain ⟨i,_,e⟩ := mem_image.mp h1; obtain ⟨j,_,f⟩ := mem_image.mp h2
    exact ⟨i,j,e,f⟩
  let shift (i : Fin (nOrd+1)) := displacement q v i - bitShift p.mask i + bitShift t.mask i
  have common (i : Fin (nOrd+1)) (hi : i ≠ miss) : ((shift i : ℤ) : ZMod M) = a-b := by
    let u := site q p.mask a i
    have ui : u ∈ S := sourceSite i hi
    obtain ⟨_,j,_,ej⟩ := liftSite u ui
    have te : i = j := by
      rcases aligned p.mask t.mask S a b x z fx fz fa fb with rfl | ⟨anchor,other⟩
      · change site v t.mask a j = site q p.mask a i at ej
        by_cases iz : i=0
        · subst i
          exact (site_injective hv hg ..) ((site_mark hv _ _).trans ((site_mark hq _ _).symm.trans ej.symm))
        have jz : j≠0 := by
          intro e; subst j
          exact iz (site_injective hq hg _ _ (ej.symm.trans ((site_mark hv _ _).trans (site_mark hq _ _).symm)))
        let e := displacement q v j + bitShift t.mask j - bitShift p.mask i
        apply And.left (b := (0 : Fin (nOrd+1))=0)
        apply sep i 0 j 0 iz jz e
        · refine .inr ⟨⟨rfl,.inl rfl⟩,?_⟩
          have := bitShift_bounds p.mask i; have := bitShift_bounds t.mask j
          have h := abs_lt.mp (displacement_small hL same j)
          dsimp only [e]; rw [abs_le]; omega
        · rw [site_signed,site_signed] at ej
          simp only [e,displacement,Int.cast_sub,Int.cast_add,Int.cast_natCast,hq.anchor,Fin.val_zero]
          linear_combination -ej
      have ma : a ∈ fullSites q p.mask a :=
        mem_image.mpr ⟨0,mem_univ _,site_mark hq ..⟩
      have mb : b ∈ fullSites v t.mask b :=
        mem_image.mpr ⟨0,mem_univ _,site_mark hv ..⟩
      rw [fa] at ma; rw [fb] at mb
      obtain rfl := (mem_insert.mp ma).resolve_right anchor
      obtain rfl := (mem_insert.mp mb).resolve_right other
      have marked := Sweep.first_unique hd hq hg fa fx (Sweep.first_candidate hd hv hg fb fz)
      have iz := (Sweep.retained hq hg fa fx i).mp ui
      have jz := (Sweep.retained hv hg fb fz j).mp (ej ▸ ui)
      let f := Sweep.fstI hd
      let e := displacement q v j - displacement q v f + bitShift t.mask j - bitShift t.mask f
        - bitShift p.mask i + bitShift p.mask f
      apply And.left (b := (0 : Fin (nOrd+1)) = 0)
      apply sep i 0 j 0 iz jz e
      · refine .inr ⟨⟨rfl,.inl rfl⟩,?_⟩
        have z1 := abs_lt.mp (displacement_small hL same j)
        have z2 := abs_lt.mp (displacement_small hL same f)
        have := bitShift_bounds t.mask j; have := bitShift_bounds t.mask f
        have := bitShift_bounds p.mask i; have := bitShift_bounds p.mask f
        dsimp only [e]; rw [abs_le]; omega
      · change site v t.mask b j = site q p.mask a i at ej
        simp only [site_signed] at ej marked
        simp only [e,displacement,f,Int.cast_add,Int.cast_sub,Int.cast_natCast]
        linear_combination marked - ej
    subst j
    change site v t.mask b i = site q p.mask a i at ej
    simp only [site_signed] at ej
    simp only [shift,displacement,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    linear_combination ej
  let first : Fin (nOrd+1) := if miss = 0 then ⟨1,by omega⟩ else 0
  have fresh : first ≠ miss := by
    dsimp [first]; split
    · next h => subst miss; exact Fin.ne_of_val_ne (by decide : (1:Nat) ≠ 0)
    · next h => exact Ne.symm h
  refine ⟨miss,p,t,shift first,?_⟩
  intro i hi
  have cong : (((shift i - shift first : ℤ)) : ZMod M) = 0 := by
    rw [Int.cast_sub,common i hi,common first fresh,sub_self]
  have h := abs_lt.mp (displacement_small hL same i)
  have h' := abs_lt.mp (displacement_small hL same first)
  have bitdiff (δ : Fin (nOrd+1) → Bool) :
      -1 ≤ bitShift δ i - bitShift δ first ∧ bitShift δ i - bitShift δ first ≤ 1 := by
    unfold bitShift
    cases δ i <;> cases δ first <;> simp
    omega
  have bp := bitdiff p.mask; have bt := bitdiff t.mask
  have equal := small_cast_inj cong (by rw [abs_lt]; dsimp only [shift]; omega)
  dsimp only [shift] at equal ⊢; omega

end Round4.Catalogue
