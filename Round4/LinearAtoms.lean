import Round4.TruncatedDraws

namespace Round4.Catalogue
open Finset
variable {M d : Nat} [NeZero M]

/-- Values with the same nonzero integer multiple modulo M are separated
by their quotient upon unwrapping that multiple. -/
private def slopeQuot (c : ℤ) (nz : c ≠ 0) (x : ZMod M) : Fin c.natAbs :=
  ⟨c.natAbs*x.val/M,(Nat.div_lt_iff_lt_mul (NeZero.pos M)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt (Int.natAbs_pos.mpr nz))⟩

private theorem unwrap {c : ℤ} (nz : c ≠ 0) {x y : ZMod M}
    (quot : c.natAbs*x.val/M=c.natAbs*y.val/M) (same : (c:ZMod M)*x = c*y) : x=y := by
  have eq : (c.natAbs:ZMod M)*x = (c.natAbs:ZMod M)*y := by
    cases c with
    | ofNat n => simpa using same
    | negSucc n => simp at same ⊢; linear_combination -same
  have mod : Nat.ModEq M (c.natAbs*x.val) (c.natAbs*y.val) :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using eq)
  change _%M=_%M at mod
  have t := Nat.mod_add_div (c.natAbs*x.val) M
  rw [mod,quot] at t
  apply ZMod.val_injective M
  exact Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr nz) (t.symm.trans (Nat.mod_add_div ..))

/-- A linear test on independent draws. With all but one coordinate
exposed, each target residue has at most |c| presentations for pivot
coefficient c. Multiplication by a unit preserves the same bound. -/
theorem linear_atom_loss (J : Nat) (hJ : J ≤ M) (coeff : Fin (d+1) → ℤ)
    (i : Fin (d+1)) (nz : coeff i ≠ 0) (unit : ZMod M) (hu : IsUnit unit) (B : Finset (ZMod M)) :
    ((truncatedDraws M J (d+1)).filter fun w => unit*(∑ j, (coeff j : ZMod M)*w j) ∈ B).card ≤
      (coeff i).natAbs * B.card * J^d := by
  classical
  let value (w : Fin (d+1) → ZMod M) := unit*(∑ j, (coeff j : ZMod M)*w j)
  let encode (w : Fin (d+1) → ZMod M) :=
    (slopeQuot (coeff i) nz (w i),(value w,fun j => w (i.succAbove j)))
  have maps (w) (hw : w ∈ (truncatedDraws M J (d+1)).filter fun w => value w ∈ B) :
      encode w ∈ univ ×ˢ (B ×ˢ truncatedDraws M J d) := by
    obtain ⟨hw,hit⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨hit,Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp hw _)⟩⟩
  have inj : Function.Injective encode := by
    intro w v same
    have eq : value w = value v := congrArg (fun k => k.2.1) same
    have quot : (slopeQuot (coeff i) nz (w i)).val = (slopeQuot (coeff i) nz (v i)).val :=
      congrArg (fun k => k.1.val) same
    have rest : (fun j => w (i.succAbove j)) = (fun j => v (i.succAbove j)) := congrArg (fun k => k.2.2) same
    have e := hu.mul_right_inj.mp eq
    rw [i.sum_univ_succAbove,i.sum_univ_succAbove] at e
    have tail : (∑ j, (coeff (i.succAbove j):ZMod M)*w (i.succAbove j)) =
        ∑ j, (coeff (i.succAbove j):ZMod M)*v (i.succAbove j) :=
      sum_congr rfl (fun j _ => congrArg ((coeff (i.succAbove j):ZMod M)*·) (congrFun rest j))
    rw [tail] at e
    funext j; exact i.succAboveCases (unwrap nz quot (add_right_cancel e)) (congrFun rest) j
  simpa [value,card_product,truncated_draws_card J hJ,Nat.mul_assoc] using card_le_card_of_injOn encode maps inj.injOn

def signedBox (M t : Nat) : Finset (ZMod M) :=
  (Icc (-(t:ℤ)) (t:ℤ)).image (Int.cast : ℤ → ZMod M)

omit [NeZero M] in
theorem signedBox_card (t : Nat) : (signedBox M t).card ≤ 2*t+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]; omega

omit [NeZero M] in
theorem mem_signedBox (t : Nat) (e : ℤ) (le : |e| ≤ (t:ℤ)) : (e:ZMod M) ∈ signedBox M t :=
  mem_image.mpr ⟨e,mem_Icc.mpr (abs_le.mp le),rfl⟩

end Round4.Catalogue
