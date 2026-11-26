import Round4.ConflictGraph

namespace Round4.Catalogue
open Finset
variable {nOrd M g L : Nat} [NeZero M]

def displacement (q v : Shape nOrd M) (i : Fin (nOrd+1)) : Int :=
  ((v i).val : Int) - (q i).val

/-- The ordered nonzero differences in a raw shape are mutually separated.
This is the part of the 6L+20 separation test needed inside a cell. -/
def Separated (L : Nat) (q : Shape nOrd M) : Prop :=
  ∀ i l j o, i ≠ l → j ≠ o → ∀ e : ℤ, |e| ≤ 6*(L:Int)+20 →
    (((q i).val : ZMod M) - (q l).val) - ((q j).val - (q o).val) = e → i = j ∧ l = o

omit [NeZero M] in
theorem displacement_small {q v : Shape nOrd M} (hL : 0 < L) (same : cell L q = cell L v)
    (i : Fin (nOrd+1)) : |displacement q v i| < L := by
  have bins : (q i).val/L = (v i).val/L := congrFun same i
  have s := Nat.mod_add_div (q i).val L
  have t := Nat.mod_add_div (v i).val L
  rw [← bins] at t
  have := Nat.mod_lt (q i).val hL
  have := Nat.mod_lt (v i).val hL
  unfold displacement
  rw [abs_lt]; omega

omit [NeZero M] in
private theorem small_cast_inj {x : Int} (zero : (x : ZMod M) = 0) (short : |x| < M) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero) short

theorem displacement_sum {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hL : 0 < L) (size : (nOrd+1)*L < M) (same : cell L q = cell L v) :
    ∑ i, displacement q v i = 0 := by
  apply small_cast_inj (M := M)
  · simp [displacement,sum_sub_distrib,hq.zeroSum,hv.zeroSum]
  · have hl := sum_le_sum (s := (univ : Finset (Fin (nOrd+1)))) (fun i _ =>
      ((abs_lt.mp (displacement_small hL same i)).1.le))
    have hr := sum_le_sum (s := (univ : Finset (Fin (nOrd+1)))) (fun i _ =>
      ((abs_lt.mp (displacement_small hL same i)).2.le))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_neg] at hl hr
    have n : ((nOrd:ℤ)+1)*L < M := by exact_mod_cast size
    rw [abs_lt]; omega

omit [NeZero M] in
private theorem paired_indices {q v : Shape nOrd M} (hL : 0 < L) (same : cell L q = cell L v)
    (sep : Separated L q) (δ ε) (a b : ZMod M) {i l j o : Fin (nOrd+1)} (il : i ≠ l) (jo : j ≠ o)
    (f : site q δ a i = site v ε b j) (h : site q δ a l = site v ε b o) : i = j ∧ l = o := by
  let e := displacement q v j - displacement q v o + bitShift ε j - bitShift ε o
    - bitShift δ i + bitShift δ l
  apply sep i l j o il jo e
  · have u := abs_lt.mp (displacement_small hL same j)
    have t := abs_lt.mp (displacement_small hL same o)
    have := bitShift_bounds ε j; have := bitShift_bounds ε o
    have := bitShift_bounds δ i; have := bitShift_bounds δ l
    unfold e; rw [abs_le]; omega
  · simp only [site_signed] at f h
    simp only [e,displacement,Int.cast_sub,Int.cast_add,Int.cast_natCast]
    linear_combination f - h

/-- An actual within-cell erasure has a single omitted diagonal. On all
surviving indices the integer displacement has one common translation and
the difference of the two real prefix masks. The full integer sum is zero. -/
theorem diagonal_form {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (hL : 0 < L) (hd : 2 ≤ nOrd) (size : (nOrd+1)*L < M)
    (room : 2*L+4 ≤ M) (same : cell L q = cell L v) (sep : Separated L q)
    (conflict : PositionalConflict q v) :
    (∑ i, displacement q v i) = 0 ∧ ∃ (miss : Fin (nOrd+1)) (p t : Prefix nOrd) (c : ℤ),
      ∀ i, i ≠ miss → displacement q v i = c + bitShift p.mask i - bitShift t.mask i := by
  refine ⟨displacement_sum hq hv hL size same,?_⟩
  obtain ⟨p,t,S,a,b,x,z,fx,_,fa,fb⟩ := conflict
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
    obtain ⟨w,hw,ne⟩ := S.exists_mem_ne (by omega) u
    obtain ⟨l,o,el,eo⟩ := liftSite w hw
    have il : i ≠ l := by rintro rfl; exact ne el.symm
    have jo : j ≠ o := by rintro rfl; exact ne (eo.symm.trans ej)
    obtain ⟨rfl,_⟩ := paired_indices hL same sep p.mask t.mask a b il jo ej.symm (el.trans eo.symm)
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
