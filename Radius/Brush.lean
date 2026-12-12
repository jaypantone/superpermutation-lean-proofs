import Radius.TimeTest

namespace Radius
open Finset Round4.Catalogue Round4.RendererRanks

attribute [local instance 10] Classical.propDecidable
variable {M k d r h T : ℕ} [NeZero M]

def brush (T : ℕ) (z : Fin k → ZMod M) (t : ZMod M) : Prop :=
  ∃ l : Fin k, ∃ v : ℕ, v ≤ T+1 ∧ z l + v = t

def nearPairs (T : ℕ) (z : Fin k → ZMod M) (y : Fin k → Fin M) : Finset (Fin k × Fin k) :=
  univ.filter fun p => ∃ v : ℕ, v ≤ T+1 ∧ z p.1 + v = (y p.2).val

def nearOrigin (T : ℕ) (z : Fin k → ZMod M) : Finset (Fin k) :=
  univ.filter fun i => ∃ v : ℕ, v ≤ T+1 ∧ z i + v = 0

def placed (q : Shape (d+1) M) (x : ZMod M) (l : Fin (d+2)) : ZMod M := (q l).val + x

def Apart (T : ℕ) (z : Fin k → ZMod M) : Prop :=
  ∀ i j : Fin k, ∀ u v : ℕ, u ≤ T+1 → v ≤ T+1 → z i + u = z j + v → i=j

theorem raw_apart {q : Shape (d+1) M} (hq : RawGeometry r h q) (x : ZMod M)
    (room : T+1≤6*(1000000*r)+20) : Apart T (placed q x) := by
  intro i j u v hu hv eq
  by_contra ne
  apply hq.zeroSeparated i j ne ((u:ℤ)-v)
  · rw [abs_le]; omega
  · unfold placed at eq; push_cast; linear_combination -eq

omit [NeZero M] in
theorem origin_card {z : Fin k → ZMod M} (ha : Apart T z) : (nearOrigin T z).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨u,hu,eu⟩ := (mem_filter.mp hi).2
  obtain ⟨v,hv,ev⟩ := (mem_filter.mp hj).2
  exact ha i j u v hu hv (eu.trans ev.symm)

omit [NeZero M] in
theorem pair_count {z : Fin k → ZMod M} (ha : Apart T z) (y : Fin k → Fin M) :
    (nearPairs T z y).card ≤ (univ.filter fun l => brush T z ((y l).val:ZMod M)).card := by
  have inj : Set.InjOn Prod.snd ((nearPairs T z y) : Set (Fin k × Fin k)) := by
    rintro ⟨i,l⟩ hi ⟨j,m⟩ hj eq
    change l = m at eq; subst m
    obtain ⟨u,hu,eu⟩ := (mem_filter.mp hi).2
    obtain ⟨v,hv,ev⟩ := (mem_filter.mp hj).2
    exact Prod.ext (ha i j u v hu hv (eu.trans ev.symm)) rfl
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro t ht
  obtain ⟨p,mem,rfl⟩ := mem_image.mp ht
  exact mem_filter.mpr ⟨mem_univ _,p.1,(mem_filter.mp mem).2⟩

def passed (z : ZMod M) (a : ℕ) := decide (M ≤ z.val + a)
def cutAt (z : ZMod M) (a : ℕ) := (z + (a:ZMod M)).val

theorem cut_eq (z : ZMod M) (a : ℕ) (small : a ≤ M) :
    cutAt z a = if passed z a then z.val+a-M else z.val+a := by
  have eq : cutAt z a = (z.val+a)%M := by
    rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val]; rfl
  rw [eq]; simp only [passed,decide_eq_true_eq]
  have := z.val_lt
  split
  · next h =>
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : z.val+a-M<M)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem passes_origin (z : ZMod M) (a : ℕ) (small : a ≤ T+1) (p : passed z a) :
    ∃ v : ℕ, v ≤ T+1 ∧ z + v = 0 := by
  have hi : M ≤ z.val+a := of_decide_eq_true p
  refine ⟨M-z.val,by omega,?_⟩
  rw [Nat.cast_sub z.val_lt.le,ZMod.natCast_zmod_val,ZMod.natCast_self]; abel

theorem changes_at (z : ZMod M) (y : Fin M) (a b : ℕ) (ha : a ≤ T+1) (hb : b ≤ T+1)
    (room : T+1 ≤ M) (wrap : passed z a = passed z b)
    (lo : cutAt z a ≤ y.val) (hi : y.val < cutAt z b) :
    ∃ v : ℕ, v ≤ T+1 ∧ z + v = y.val := by
  rw [cut_eq z a (ha.trans room),wrap] at lo
  rw [cut_eq z b (hb.trans room)] at hi
  have := z.val_lt
  split_ifs at lo hi
  · next p =>
    have w : M ≤ z.val + b := of_decide_eq_true p
    have w' : M ≤ z.val + a := of_decide_eq_true (wrap.trans p)
    refine ⟨y.val+M-z.val,by omega,?_⟩
    rw [Nat.cast_sub (by omega : z.val ≤ y.val+M), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self]
    abel
  · refine ⟨y.val-z.val,by omega,?_⟩
    rw [Nat.cast_sub (by omega : z.val ≤ y.val),ZMod.natCast_zmod_val]; abel

end Radius
