import Radius.Pattern

namespace Radius
open Finset Round4.Catalogue Round4.RendererRanks
variable {k M T d J : ℕ} [NeZero M]

def amount (t : ℕ) (p : Fin k → Bool) (i : Fin k) := t + (p i).toNat

theorem amount_bound {t : ℕ} (le : t ≤ T) (p : Fin k → Bool) (i : Fin k) :
    amount t p i ≤ T+1 := by
  unfold amount; cases p i <;> simp <;> omega

theorem frozen_motion (room : T+1 ≤ M) (q : Shape (d+1) M) (x : ZMod M)
    (apart : Apart T (placed q x)) (j u : Fin (d+2)) (y : Fin (d+2) → Fin M)
    {t t' : ℕ} (ht : t ≤ T) (hu : t' ≤ T) (p p' : Fin (d+2) → Bool)
    (same : pattern T (placed q x) y (amount t p) = pattern T (placed q x) y (amount t' p')) :
    let f := frozenRank q (x+t) j u y p
    let g := frozenRank q (x+t') j u y p'
    (∀ v, v ≠ u → f v = g v) ∧
      (f u:ℤ)-g u = (amount t p j:ℤ)-amount t' p' j := by
  let z := placed q x
  let a := amount t p
  let b := amount t' p'
  let c (l) := cutAt (z l) (a l)
  let e (l) := cutAt (z l) (b l)
  have id (m : ℕ) (p : Fin (d+2) → Bool) (l) :
      nextSite (((q l).val:ZMod M)+(x+(m:ZMod M))) (p l) = cutAt (z l) (amount m p l) := by
    dsimp only [z,placed,cutAt,nextSite,amount]; push_cast; rw [← add_assoc,← add_assoc]
  have hc : ∀ i, a i ≤ T+1 := amount_bound ht p
  have he : ∀ i, b i ≤ T+1 := amount_bound hu p'
  have guard (i l) : c i ≤ (y l).val ↔ e i ≤ (y l).val := guard_eq room hc he same i l
  have comp (i) : c i < c j ↔ e i < e j := slot_eq room apart hc he same i j
  let Y := univ.image y
  have sameY : Y.filter (fun v => v.val < c j) = Y.filter (fun v => v.val < e j) := by
    apply filter_congr
    intro v hv
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv
    exact not_le.symm.trans ((not_congr (guard j l)).trans not_le)
  have sub (m) (h : m < M) : (Y.filter fun v => v.val<m).card ≤ m := by
    let r : Fin M := ⟨m,h⟩
    have cap : (Y.filter fun v => v.val<m) ⊆ Iio r :=
      fun _ hv => mem_Iio.mpr (mem_filter.mp hv).2
    exact (card_le_card cap).trans_eq (Fin.card_Iio _)
  intro f g
  constructor
  · intro v ne
    dsimp only [f,g,frozenRank]
    simp only [id,ite_eq_right ne]
    change _ + (univ.filter fun l => l≠j ∧ c l ≤ (y v).val).card =
      _ + (univ.filter fun l => l≠j ∧ e l ≤ (y v).val).card
    simp_rw [guard]
  · have sameX : (univ.filter fun l => l≠j ∧ c l<c j) = (univ.filter fun l => l≠j ∧ e l<e j) := by
      ext; simp [comp]
    dsimp only [f,g,frozenRank]; simp only [id,ite_true]
    let A := (univ.filter fun l => l≠j ∧ c l<c j).card
    let B := (univ.filter fun l => l≠j ∧ e l<e j).card
    change ((c j - (Y.filter fun v => v.val<c j).card + A:ℕ):ℤ) -
      ((e j - (Y.filter fun v => v.val<e j).card + B:ℕ):ℤ) = (a j:ℤ)-b j
    have AB : A = B := congrArg Finset.card sameX
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (sub (c j) (ZMod.val_lt _)),
      Nat.cast_sub (sub (e j) (ZMod.val_lt _)),AB,sameY]
    have exp : (c j:ℤ)-e j = (a j:ℤ)-b j := same_motion room hc he same j
    omega

end Radius
