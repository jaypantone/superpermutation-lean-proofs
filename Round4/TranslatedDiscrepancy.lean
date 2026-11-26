import Round4.ShapeDiscrepancy

namespace Round4.Catalogue
open Finset Real
variable {M d r : Nat} [NeZero M]

private def before (t x : Nat) : ℝ := if t<x then 1 else 0

private theorem sub_val (z a : ZMod M) :
    (z-a).val = if a.val≤z.val then z.val-a.val else M-(a.val-z.val) := by
  split_ifs with h
  · exact ZMod.val_sub h
  · have ne : a-z≠0 := sub_ne_zero.mpr (by intro eq; subst a; omega)
    rw [← neg_sub a z,ZMod.neg_val,ite_eq_right ne,ZMod.val_sub (by omega)]

/-- Every translated arc of length x has discrepancy at most 26√r. Both
prefixes in the difference are balanced, including arcs crossing zero. -/
theorem translated_discrepancy (q : Shape (d+1) M) (bal : BalancedShape r q)
    (a : ZMod M) (x : Nat) (hx : x≤M) :
    |(∑ i, if ((((q i).val:ZMod M)-a).val<x) then (1:ℝ) else 0) - (d+2)*((x:ℝ)/M)| ≤ 26*√(r:ℝ) := by
  let F (y : Nat) := ∑ i, before (q i).val y
  have err (y) (hy : y≤M) : -13*√(r:ℝ) ≤ F y-(d+2)*((y:ℝ)/M) ∧
      F y-(d+2)*((y:ℝ)/M) ≤ 13*√(r:ℝ) := by
    simpa only [neg_mul,F,before] using abs_le.mp (bal y hy)
  have aM := a.val_lt
  have mp : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  let Q (i : Fin (d+2)) := (((q i).val:ZMod M)-a).val
  have coordinate (i) : Q i = if a.val≤(q i).val then (q i).val-a.val else M-(a.val-(q i).val) := by
    simp only [Q,sub_val,ZMod.val_natCast_of_lt (q i).isLt]
  change |(∑ i, before (Q i) x) - (d+2)*((x:ℝ)/M)| ≤ _
  obtain ⟨al,ah⟩ := err a.val aM.le
  by_cases noWrap : a.val+x≤M
  · have eq (i) : before (Q i) x = before (q i).val (a.val+x)-before (q i).val a.val := by
      have := (q i).isLt; rw [coordinate]; unfold before; split_ifs <;> norm_num <;> omega
    simp_rw [eq]; rw [sum_sub_distrib,abs_le]
    change -_ ≤ F (a.val+x)-F a.val-(d+2)*((x:ℝ)/M) ∧ _ ≤ _
    obtain ⟨l,u⟩ := err (a.val+x) noWrap; push_cast at l u
    rw [add_div,mul_add] at l u
    dsimp only [F] at l u al ah ⊢
    constructor <;> linarith
  · let y := a.val+x-M
    have yy : y≤M := by dsimp [y]; omega
    have eq (i) : before (Q i) x = 1-before (q i).val a.val+before (q i).val y := by
      have := (q i).isLt; rw [coordinate]; unfold before; dsimp [y]; split_ifs <;> norm_num <;> omega
    simp_rw [eq]; rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,abs_le]
    change -_ ≤ ((d+2:Nat):ℝ)-F a.val+F y-(d+2)*((x:ℝ)/M) ∧ _ ≤ _
    obtain ⟨l,u⟩ := err y yy
    have yeq : (y:ℝ)=(a.val:ℝ)+x-M := by
      dsimp [y]; rw [Nat.cast_sub (by omega : M≤a.val+x),Nat.cast_add]
    rw [yeq] at l u
    push_cast
    have shift : (d+2:ℝ)*(((a.val:ℝ)+x-M)/M) = (d+2)*(a.val/M)+(d+2)*(x/M)-(d+2) := by field_simp
    rw [shift] at l u
    dsimp only [F] at l u al ah ⊢
    constructor <;> linarith

private theorem one_site {ι : Type} [Fintype ι] (z : ι → ZMod M) (inj : Function.Injective z) (n : Nat) :
    (∑ i, if (z i).val=n then (1:ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  exact_mod_cast (card_le_one.mpr (fun i hi j hj => inj (ZMod.val_injective M
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))) :
    (univ.filter fun i => (z i).val=n).card ≤ 1)

private theorem perturbed_prefix {ι : Type} [Fintype ι] (z : ι → ZMod M) (inj : Function.Injective z)
    (p : ι → Bool) (x : Nat) :
    |(∑ i, before ((z i)+(p i).toNat).val x)-(∑ i, before (z i).val x)| ≤ 1 := by
  let delta i := before ((z i)+(p i).toNat).val x-before (z i).val x
  have step (i) : -(if (z i).val=x-1 then (1:ℝ) else 0) ≤ delta i ∧
      delta i ≤ (if (z i).val=M-1 then (1:ℝ) else 0) := by
    have limit := (z i).val_lt
    cases hp : p i with
    | false => dsimp [delta]; simp [hp]; split_ifs <;> norm_num
    | true =>
      have add : (z i+1).val = ((z i).val+1)%M := by
        rw [← ZMod.natCast_zmod_val (z i),← Nat.cast_one (R := ZMod M),← Nat.cast_add,ZMod.val_natCast]
        simp
      simp only [delta,hp,Bool.toNat_true,Nat.cast_one,add,before]
      by_cases interior : (z i).val+1<M
      · rw [Nat.mod_eq_of_lt interior]; split_ifs <;> norm_num <;> omega
      · rw [show (z i).val+1=M by omega,Nat.mod_self]; split_ifs <;> norm_num <;> omega
  rw [← sum_sub_distrib,abs_le]
  have low := sum_le_sum (s := univ) (fun i _ => (step i).1)
  have hi := sum_le_sum (s := univ) (fun i _ => (step i).2)
  rw [sum_neg_distrib] at low
  exact ⟨le_trans (neg_le_neg (one_site z inj (x-1))) low,hi.trans (one_site z inj (M-1))⟩

/-- The actual distinct stationary cuts after arbitrary binary phases,
viewed from the given origin. -/
theorem phased_discrepancy (q : Shape (d+1) M) (sorted : StrictMono q) (bal : BalancedShape r q)
    (p : Fin (d+2) → Bool) (a : ZMod M) (x : Nat) (hx : x≤M) :
    |(∑ i, if ((((q i).val:ZMod M)-a+(p i).toNat).val<x) then (1:ℝ) else 0) -
      (d+2)*((x:ℝ)/M)| ≤ 26*√(r:ℝ)+1 := by
  let z i := ((q i).val:ZMod M)-a
  have inj : Function.Injective z := by
    intro i j same; apply sorted.injective; apply Fin.ext
    have h : ((q i).val:ZMod M) = (q j).val := by
      change ((q i).val:ZMod M)-a = (q j).val-a at same
      linear_combination same
    have eq := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt (q _).isLt] using eq
  have bare := abs_le.mp (translated_discrepancy q bal a x hx)
  have changeCount := abs_le.mp (perturbed_prefix z inj p x)
  dsimp [z,before] at changeCount
  rw [abs_le]; constructor <;> linarith

end Round4.Catalogue
