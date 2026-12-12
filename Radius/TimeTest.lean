import Radius.Observed

namespace Radius
open Finset Round4.Catalogue Round4.RendererRanks
variable {d r M h T J k : ℕ} [NeZero M]

def Spaced (T : ℕ) (f : Fin k → ℕ) : Prop := ∀ i l, i ≠ l → T < |(f i : ℤ) - f l|

theorem spacing (J : ℕ) {q v : Shape (d+1) M} (av : RawGeometry r h v)
    (hg : 0 < h-1) (ev : Even (d+2)) (div : J ∣ M)
    (wide : 2*(T+1)+2 ≤ 6*(1000000*r)+20)
    (t : ZMod M) (j u : Fin (d+2)) {y : Fin (d+2) → Fin M}
    (inj : Function.Injective y) (test : SingleTime q t j u y v) :
    ∃ p, let a := frozenRank q t j u y p
         Spaced (2*(T+1)) a ∧ Near 5 (alt J a) (tint J v) := by
  obtain ⟨p,c,s,w,f⟩ := test
  let a := frozenRank q t j u y p
  have card : (observedSet M a c.val).card = d+2 := by
    rw [← f,fullSites,card_image_of_injective _ (site_injective av.coding.gaps hg ..)]
    simp
  have aclose := observed_near J ev div (frozen_inside q t j u inj p) c.val
    (by have := c.isLt; omega) card (v := tint J v)
    (f ▸ shape_close J ev div av.coding.gaps hg s w)
  refine ⟨p,?_,aclose⟩
  have hit (i : Fin (d+2)) : ∃ l, site v s.mask w l = (insertAfter a c.val i : ZMod M) := by
    have seen : (insertAfter a c.val i : ZMod M) ∈ fullSites v s.mask w := by
      rw [f]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨l,_,he⟩ := mem_image.mp seen
    exact ⟨l,he⟩
  intro i l ne
  obtain ⟨a1,x⟩ := hit i
  obtain ⟨a2,z⟩ := hit l
  have two : a2 ≠ a1 := fun eq => ne ((observed_bound c.val card).2 (x.symm.trans (eq ▸ z)))
  let e : ℤ := (insertAfter a c.val i:ℤ)-insertAfter a c.val l-
    (s.mask a1).toNat+(s.mask a2).toNat
  change _ < |(a i : ℤ) - a l|
  by_contra! b
  apply av.zeroSeparated a2 a1 two e
  · have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have := bit (s.mask a1); have := bit (s.mask a2)
    have margin (m) : a m ≤ insertAfter a c.val m ∧ insertAfter a c.val m ≤ a m+1 := by
      unfold insertAfter; split <;> omega
    have := margin i; have := margin l
    have cap : 2*((T:ℤ)+1)+2 ≤ 6*((1000000*r:ℕ):ℤ)+20 := by exact_mod_cast wide
    rw [abs_le] at b ⊢; dsimp only [e]; omega
  · dsimp only [e]; push_cast
    unfold site at x z
    linear_combination x - z

theorem ord_stable {a b : Fin k → ℕ} (separate : Spaced (2*(T+1)) a)
    (near : ∀ i, |(a i : ℤ)-b i| ≤ (T:ℤ)+1) : ord a = ord b := by
  apply same_ord
  intro i j
  by_cases ne : i=j
  · subst j; simp
  have sep := separate i j ne
  have lo := abs_le.mp (near i)
  have hi := abs_le.mp (near j)
  rw [lt_abs] at sep; omega

theorem alt_move (J : ℕ) {a b : Fin k → ℕ} (u : Fin k)
    (same : ∀ i, i ≠ u → a i = b i) (move : ℤ)
    (motion : (a u:ℤ) - b u = move) (sameOrder : ord a = ord b) :
    alt J a - alt J b = (-1:ZMod J) ^ ord a u * (move:ZMod J) := by
  unfold alt
  rw [← sameOrder,← sum_sub_distrib, sum_eq_single u]
  · rw [← mul_sub,← motion,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  · intro i _ ne; rw [same i ne,sub_self]
  · simp

end Radius
