import Crest.Stripes
import Radius.Brush

/-! A unit change to a single stationary cut contributes only if it
crosses one of the designated guards. The even number of guards is what
makes the wrap at zero harmless. -/
namespace Crest
open Finset Radius Round4.Catalogue
variable {M k r T d : ℕ} [NeZero M]

theorem stripe_next (y : Fin k → Fin M) (inj : Function.Injective y) (ev : Even k)
    (x : ZMod M) (away : ∀ i, x≠(y i).val) (p : Bool) :
    stripe y (x+(p.toNat:ZMod M)) = stripe y x := by
  cases p with
  | false => simp
  | true =>
    simp only [Bool.toNat_true,Nat.cast_one]
    have cast : x+1=((x.val+1:ℕ):ZMod M) := by rw [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one]
    rw [cast]
    have off (i) : x.val≠(y i).val := by
      intro e; apply away i; rw [←e,ZMod.natCast_zmod_val]
    by_cases lt : x.val+1<M
    · unfold stripe; apply sum_congr rfl; intro i _
      rw [ZMod.val_natCast_of_lt lt]
      have := off i
      split_ifs <;> first | rfl | omega
    · have eq : x.val+1=M := by have := x.val_lt; omega
      rw [eq,ZMod.natCast_self]
      have out (i) : ¬x.val ≤ (y i).val := by have := off i; have := (y i).isLt; omega
      have h : Function.Injective (fun i => (y i).val) := Fin.val_injective.comp inj
      have zero := (sum_ord h (fun i => (-1:ℤ)^i)).trans (partial_sum k)
      rw [Nat.even_iff.mp ev,Nat.cast_zero] at zero
      simpa only [stripe,rank,ZMod.val_zero,Nat.zero_le,ite_true,mul_one,out,ite_false,mul_zero,sum_const_zero] using zero

noncomputable def layer (y : Fin k → Fin M) (z : Fin k → ZMod M) :=
  ∑ l, stripe y (z l)

theorem partial_shift (y : Fin k → Fin M) (inj : Function.Injective y) (ev : Even k)
    (z : Fin k → ZMod M) (p : Fin k → Bool) (few : (nearPairs T z y).card ≤ 10) :
    |layer y (fun l => z l+(p l).toNat)-layer y z| ≤ 20 := by
  classical
  let I := (nearPairs T z y).image Prod.fst
  let f := fun l => stripe y (z l+(p l).toNat)-stripe y (z l)
  have small : I.card≤10 := card_image_le.trans few
  have supp (l) (_ : l∈(univ : Finset (Fin k))) (hl : l∉I) : f l=0 := by
    apply sub_eq_zero.mpr
    refine stripe_next y inj ev _ (fun i e => ?_) _
    exact hl (mem_image.mpr ⟨(l,i),mem_filter.mpr ⟨mem_univ _,0,Nat.zero_le _,by simpa using e⟩,rfl⟩)
  rw [layer,layer,←sum_sub_distrib]
  change |∑ i, f i| ≤ 20
  rw [←sum_subset (subset_univ I) supp]
  calc
    _ ≤ ∑ i∈I, |f i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i∈I, (2:ℤ) := sum_le_sum (fun i _ =>
      (abs_sub ..).trans ((add_le_add (stripe_bound _ inj _) (stripe_bound _ inj _)).trans (by decide)))
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; omega

theorem translation (y : Fin (d+2) → Fin M) (inj : Function.Injective y)
    (q : Shape (d+1) M) (limit : Steady r q y) (t : ZMod M) :
    |layer y (placed q t)-layer y (placed q 0)| ≤ (reach r:ℤ)+2 := by
  have b := limit t
  have mark := abs_sub (stripe y (((q 0).val:ZMod M)+t)) (stripe y ((q 0).val:ZMod M))
  have m := mark.trans (add_le_add (stripe_bound y inj _) (stripe_bound y inj _))
  unfold layer placed
  simp only [add_zero]
  rw [←sum_sub_distrib,Fin.sum_univ_succ]
  apply (abs_add_le ..).trans
  exact (add_le_add m b.le).trans (by omega)
end Crest
