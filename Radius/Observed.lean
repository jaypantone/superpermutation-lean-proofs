import Radius.Mask
import Round4.SingleTimeLists

namespace Radius
open Finset Round4.Catalogue Round4.RendererRanks
variable {k J M n g d r h : ℕ} [NeZero M]

def insertAfter (a : Fin k → ℕ) (c : ℕ) (i : Fin k) :=
  a i + (if ord a i < c then 0 else 1)

theorem monotone_after (a : Fin k → ℕ) (c : ℕ) (i j : Fin k) :
    insertAfter a c i < insertAfter a c j ↔ a i < a j := by
  have le (l m) (h : a l ≤ a m) : ord a l ≤ ord a m :=
    card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hz).2 h⟩)
  unfold insertAfter
  constructor
  · intro lt; by_contra! no
    have := le j i no; split_ifs at lt <;> omega
  · intro lt
    have := le i j lt.le; split_ifs <;> omega

omit [NeZero M] in
theorem observed_bound {a : Fin k → ℕ} (c : ℕ) (z : (observedSet M a c).card = k) :
    Function.Injective a ∧ Function.Injective (fun i => (insertAfter a c i:ZMod M)) := by
  have inj : Function.Injective (fun i => (insertAfter a c i:ZMod M)) := by
    have card : (univ.image fun i => (insertAfter a c i : ZMod M)).card = (univ : Finset (Fin k)).card :=
      z.trans (by simp)
    exact fun i j eq => (card_image_iff.mp card) (mem_univ i) (mem_univ j) eq
  refine ⟨fun i j e => inj ?_,inj⟩
  apply congrArg (fun n : ℕ => (n:ZMod M))
  have cmp : ord a i = ord a j := by unfold ord; rw [e]
  rw [insertAfter,insertAfter,e,cmp]

theorem observed_near (J : ℕ) (ev : Even k) (div : J ∣ M) {a : Fin k → ℕ}
    (ha : ∀ i, a i < M) (c : ℕ) (hc : c ≤ k) (z : (observedSet M a c).card = k)
    {v : ZMod J} (ok : Near 4 (around J (observedSet M a c)) v) :
    Near 5 (alt J a) v := by
  obtain ⟨inj,sep⟩ := observed_bound c z
  have small (i) : insertAfter a c i ≤ M := by have := ha i; unfold insertAfter; split <;> omega
  have rot : around J (observedSet M a c) = alt J (insertAfter a c) ∨
      around J (observedSet M a c) = -alt J (insertAfter a c) := by
    have u := around_translate J ev div (insertAfter a c) small sep 0
    simp only [add_zero] at u
    exact u
  have close : Near 4 (alt J (insertAfter a c)) v := by
    rcases rot with eq|eq
    · rwa [eq] at ok
    · rw [eq] at ok; simpa only [neg_neg] using ok.opposite
  have delta := close.translate (c := ((c%2:ℕ):ℤ)) (by rw [abs_le]; omega)
  have sum : alt J (insertAfter a c) = alt J a - ↑(c%2) := by
    have rank : ord (insertAfter a c) = ord a := same_ord (monotone_after a c)
    unfold alt
    rw [rank]
    simp only [insertAfter,Nat.cast_add,apply_ite (Nat.cast : ℕ → ZMod J),Nat.cast_zero,Nat.cast_one,
      mul_add,sum_add_distrib,alt_suffix J ev inj c hc,sub_eq_add_neg]
  rw [sum,Int.cast_natCast,sub_add_cancel] at delta
  exact delta

omit [NeZero M] in
theorem count_remaining (Y : Finset (Fin M)) (x : ℕ) (hx : x < M) :
    x-(Y.filter fun y => y.val<x).card + Y.card ≤ M := by
  let a : Fin M := ⟨x,hx⟩
  have eq : Y.filter (fun y => y.val<x) = Y ∩ Iio a := by
    ext i; simp [a,Fin.lt_def]
  have one := card_union_add_card_inter Y (Iio a)
  have cap := card_le_univ (Y ∪ Iio a)
  rw [Fin.card_Iio] at one
  rw [Fintype.card_fin] at cap
  change _ = Y.card + x at one
  have := card_le_univ Y; rw [Fintype.card_fin] at this
  rw [eq]; omega

theorem frozen_inside (q : Shape (d+1) M) (t : ZMod M) (j u : Fin (d+2)) {y : Fin (d+2) → Fin M}
    (inj : Function.Injective y) (p : Fin (d+2) → Bool) (v : Fin (d+2)) :
    frozenRank q t j u y p v < M := by
  unfold frozenRank
  let cuts (l) := nextSite (((q l).val:ZMod M)+t) (p l)
  let x := if v=u then cuts j else (y v).val
  have low : x < M := by
    dsimp [x]; split
    · exact ZMod.val_lt _
    · exact (y v).isLt
  have base := count_remaining (univ.image y) x low
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at base
  have bound : (univ.filter fun l => l≠j ∧ (if v=u then cuts l<x else cuts l≤x)).card < d+2 := by
    apply lt_of_le_of_lt (card_le_card (show _ ⊆ univ.erase j from
      fun _ hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.1,mem_univ _⟩))
    simp
  exact lt_of_lt_of_le (Nat.add_lt_add_left bound _) base

end Radius
