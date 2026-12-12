import Arrow.Positions

/-! A linear code for both time orders. -/
namespace Sweep
open Round4.Catalogue Finset Arrow
variable {n b d h : ℕ}

abbrev Marks := Fin 3 → ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7
abbrev Check (b d : ℕ) := Marks × Grid.Code b d

def marks (h : ℕ) (A : Table) : Marks := fun s =>
  (A s 0, A s 1, A s (h-2), A s (h-1), mass h A s)

def encode (b d : ℕ) (U : Fin (n+1) → ℤ) : Check b d :=
  (marks (n/3) (pack U), sketch b d (n/3) (pack U))

theorem encode_sub (b d : ℕ) (U V : Fin (n+1) → ℤ) :
    encode b d (U-V) = encode b d U - encode b d V := by
  have e : pack (U-V) = fun s t => pack U s t - pack V s t := rfl
  rw [encode,e,sketch_diff]
  apply Prod.ext
  · funext s
    simp only [encode,marks,Prod.fst_sub,Pi.sub_apply,mass_diff,Int.cast_sub]; rfl
  · rfl

theorem mark_conditions {A : Table} (z : marks h A = 0) (s : ℕ) (hs : s<3) :
    (∀ t, t<h → (t<2 ∨ h≤t+2) → (7:ℤ) ∣ A s t) ∧ (7:ℤ) ∣ mass h A s := by
  have p := congrFun z ⟨s,hs⟩
  simp only [marks,Pi.zero_apply,Prod.mk_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at p
  refine ⟨?_,p.2.2.2.2⟩
  intro t ht edge
  rcases show t=0 ∨ t=1 ∨ t=h-2 ∨ t=h-1 by omega with rfl|rfl|rfl|rfl
  · exact p.1
  · exact p.2.1
  · exact p.2.2.1
  · exact p.2.2.2.1

theorem residue_rigidity (eq : n=3*h) (big : 4≤h) (hb : 0<b) (hk : n+1 < b^d)
    (U : Fin (n+1) → Int) (anchor : U 0 = 0) (sumU : |∑ i, U i| ≤ n)
    (zero : encode b d U = 0)
    (miss : Fin (n+1)) (p1 p2 : Prefix n) (c : Int)
    (form : ∀ i, i ≠ miss → U i = c + bitShift p1.mask i - bitShift p2.mask i) :
    ∀ i, i ≠ miss → U i = 0 := by
  have c0 (ne : miss ≠ 0) : c=0 := by
    have e := form 0 (Ne.symm ne); simp [anchor,bitShift] at e; omega
  have cb : -3 ≤ c ∧ c ≤ 3 := by
    by_cases hz : miss=0
    · have lim (i : Fin n) : c-2 ≤ U i.succ ∧ U i.succ ≤ c+2 := by
        rw [form i.succ (hz ▸ Fin.succ_ne_zero _)]
        have := bitShift_bounds p1.mask i.succ; have := bitShift_bounds p2.mask i.succ; omega
      rw [Fin.sum_univ_succ,anchor,zero_add,abs_le] at sumU
      have lo := sum_le_sum (s := univ) (fun i _ => (lim i).1)
      have hi := sum_le_sum (s := univ) (fun i _ => (lim i).2)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lo hi
      have pos : 0 < (n:ℤ) := by omega
      constructor
      · by_contra! h; nlinarith
      · by_contra! h; nlinarith
    · rw [c0 hz]; decide
  let a := c - (p1.mask 0).toNat + (p2.mask 0).toNat
  have phr : ∀ s, s<3 → ∀ t, t<h → (s≠laneMiss miss ∨ t≠rowMiss miss) →
      pack U s t = a+delta t ((profile p1).lane s)-delta t ((profile p2).lane s) := by
    intro s hs t ht ne
    rw [←profile_mask eq p1 hs ht,←profile_mask eq p2 hs ht,pack,form _ (away eq _ hs ht ne)]
    unfold bitShift a; ring
  have endp : marks h (pack U) = 0 := by simpa [encode,show n/3=h by omega] using congrArg Prod.fst zero
  have code : sketch b d h (pack U) = 0 := by simpa [encode,show n/3=h by omega] using congrArg Prod.snd zero
  have rim : Rim h (laneMiss miss) (rowMiss miss) a (profile p1) (profile p2) := by
    intro s hs t ht edge ne
    rw [←phr s hs t ht ne]
    have mod := (mark_conditions endp s hs).1 t ht edge
    unfold pack at mod ⊢
    have one := bitShift_bounds p1.mask (place n s t)
    have two := bitShift_bounds p2.mask (place n s t)
    have e := form _ (away eq _ hs ht ne)
    omega
  have r := recover hb (by omega : h<b^d) (row_bound eq big miss) big
    (legal eq p1) (legal eq p2) rim code (fun s hs => (mark_conditions endp s hs).2) phr
  intro i im
  by_cases hd : i=0
  · subst i; exact anchor
  obtain ⟨s,t,hs,ht,ne,rfl⟩ := whole eq i miss hd im
  exact r s hs t ht ne

end Sweep
