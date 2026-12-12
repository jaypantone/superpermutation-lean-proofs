import Radius.Alternation

namespace Radius
open Finset
variable {k J M : ℕ} [NeZero M]

def around (J : ℕ) (S : Finset (ZMod M)) : ZMod J :=
  ∑ i ∈ S, (-1 : ZMod J)^((S.filter fun z => z.val < i.val).card) * i.val

omit [NeZero M] in
theorem around_image (J : ℕ) {a : Fin k → ZMod M} (ha : Function.Injective a) :
    around J (univ.image a) = alt J (fun i => (a i).val) := by
  rw [around, Finset.sum_image ha.injOn]
  apply sum_congr rfl
  intro i _
  rw [Finset.filter_image,card_image_of_injective _ ha]; rfl

def wrapped (M x : ℕ) : ℕ := if x < M then 0 else 1

omit [NeZero M] in
theorem wrap_formula {x z : ℕ} (hx : x ≤ M) (hz : z < M) :
    (x+z)%M + wrapped M (x+z)*M = x+z := by
  unfold wrapped
  split
  · next h => rw [Nat.mod_eq_of_lt h]; simp
  · next h => rw [Nat.mod_eq_sub_mod (by omega : M ≤ x+z),Nat.mod_eq_of_lt (by omega : x+z-M < M)]
              simp; omega

omit [NeZero M] in
theorem wrap_cmp {x y z : ℕ} (hx : x ≤ M) (hy : y ≤ M) (hz : z < M)
    (_no : x ≠ 0 ∨ y ≠ M) (back : y ≠ 0 ∨ x ≠ M) :
    (if (x+z)%M < (y+z)%M then 1 else 0) + wrapped M (y+z) =
    (if x<y then 1 else 0) + wrapped M (x+z) := by
  have a := wrap_formula hx hz
  have b := wrap_formula hy hz
  unfold wrapped at *
  split_ifs at * <;> simp only [zero_mul,one_mul] at * <;> omega

theorem after_wrap (a : Fin k → ℕ) (ha : ∀ i, a i ≤ M)
    (separate : Function.Injective fun i => (a i : ZMod M)) (z : ZMod M) (i : Fin k) :
    let b (l) := ((a l:ZMod M)+z).val
    let jump l := wrapped M (a l + z.val)
    ord b i + k*jump i = ord a i + ∑ l, jump l := by
  intro b jump
  have ends (i j) : a i ≠ 0 ∨ a j ≠ M := by
    by_contra! bad
    have eq : i=j := separate (by simp [bad.1,bad.2])
    have := NeZero.pos M
    subst j; omega
  have written (l) : b l = (a l + z.val) % M := by
    rw [← ZMod.val_natCast, Nat.cast_add,ZMod.natCast_zmod_val]
  have cmp (l) := wrap_cmp (ha l) (ha i) z.val_lt (ends l i) (ends i l)
  let f (l) := (if b l < b i then 1 else 0) + jump i
  let g (l) := (if a l < a i then 1 else 0) + jump l
  have eq : ∑ l, f l = ∑ l, g l := by
    apply sum_congr rfl; intro l _
    simpa only [f,g,jump,written] using cmp l
  simpa only [ord,f,g,sum_add_distrib,Finset.sum_boole,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,Nat.cast_id] using eq

theorem around_translate (J : ℕ) (ev : Even k) (div : J ∣ M)
    (a : Fin k → ℕ) (ha : ∀ i, a i ≤ M)
    (separate : Function.Injective fun i => (a i : ZMod M)) (z : ZMod M) :
    around J (univ.image fun l => (a l:ZMod M)+z) = alt J a ∨
    around J (univ.image fun l => (a l:ZMod M)+z) = -alt J a := by
  let b (l) := ((a l:ZMod M)+z).val
  let j := ∑ l, wrapped M (a l + z.val)
  have inj : Function.Injective a := fun _ _ h => separate (congrArg (fun n : ℕ => (n:ZMod M)) h)
  have stable (l) : (-1 : ZMod J)^(ord b l) = (-1 : ZMod J)^j * (-1 : ZMod J)^(ord a l) := by
    have cmp := after_wrap a ha separate z l
    have ee : Even (k * wrapped M (a l + z.val)) := ev.mul_right _
    have vanish : (-1:ZMod J)^(k * wrapped M (a l + z.val)) = 1 := ee.neg_one_pow
    rw [← pow_add, Nat.add_comm j, ← cmp, pow_add, vanish,mul_one]
  have val (l) : (b l:ZMod J) = a l + (z.val:ZMod J) := by
    have hx : b l = (a l + z.val) % M := by
      rw [← ZMod.val_natCast, Nat.cast_add,ZMod.natCast_zmod_val]
    have h := congrArg (fun n : ℕ => (n:ZMod J)) (wrap_formula (ha l) z.val_lt)
    have zero : (M:ZMod J) = 0 := (ZMod.natCast_eq_zero_iff M J).mpr div
    simpa only [hx,Nat.cast_add,Nat.cast_mul,zero,mul_zero,add_zero] using h
  have cal : alt J b = (-1 : ZMod J)^j * alt J a := by
    unfold alt
    simp only [stable,val,mul_assoc,mul_add,sum_add_distrib,← mul_sum,← sum_mul,alt_cancel J ev inj,zero_mul,mul_zero,add_zero]
  rw [around_image J (fun _ _ eq => separate (add_right_cancel eq)),show alt J (fun i => ((a i:ZMod M)+z).val) = _ from cal]
  rcases sign_power (J := J) j with e|e <;> simp [e]

end Radius
