import Round4.LinearAtoms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Nat.GCD.Basic

namespace Round4.ModularMinor
open Finset Matrix Round4.Catalogue
variable {n M : Nat} [NeZero M]

def rowNorm (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Nat := ∑ j, (A i j).natAbs

private theorem fine_inj {T : Nat} (tpos : 0<T) (A : Matrix (Fin n) (Fin n) ℤ)
    (unit : IsUnit ((A.det:ℤ):ZMod (M*T+1))) (c : Fin n → ℤ) :
    Function.Injective (fun p : (Fin n → ZMod M) × (Fin n → Fin T) =>
      fun i => ∑ j, (A i j:ZMod (M*T+1))*(T*(p.1 j).val+(p.2 j).val)+(T:ZMod (M*T+1))*c i) := by
  intro p q eq
  let K := ZMod (M*T+1)
  let mat : Matrix (Fin n) (Fin n) K := A.map (Int.cast : ℤ → K)
  have iu : IsUnit mat := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit ((A.map (Int.cast : ℤ → ZMod (M*T+1))).det)
    rw [← Int.cast_det]; exact unit
  let digits (p : (Fin n → ZMod M) × (Fin n → Fin T)) (i : Fin n) : Nat := T*(p.1 i).val+(p.2 i).val
  have left : mat.mulVec (fun i => (digits p i:K))=mat.mulVec (fun i => (digits q i:K)) := by
    funext i; have e := congrFun eq i
    dsimp only at e
    change ∑ j, (A i j:ZMod (M*T+1))*(digits p j:ZMod (M*T+1)) = ∑ j, (A i j:ZMod (M*T+1))*(digits q j:ZMod (M*T+1))
    dsimp only [digits]; push_cast; exact add_right_cancel e
  have same := Matrix.mulVec_injective_of_isUnit iu left
  have digits_lt (p : (Fin n → ZMod M) × (Fin n → Fin T)) (i : Fin n) : digits p i < M*T+1 := by
    have a := (p.1 i).val_lt
    have b := (p.2 i).isLt
    have end_ := Nat.mul_le_mul_left T (show (p.1 i).val+1≤M by omega)
    dsimp [digits]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm T M] at end_; omega
  have nat_eq (i) : digits p i=digits q i := by
    have e := congrArg ZMod.val (congrFun same i)
    simpa only [ZMod.val_natCast_of_lt (digits_lt _ _)] using e
  apply Prod.ext
  · funext i; apply ZMod.val_injective M
    have e := congrArg (· / T) (nat_eq i)
    simpa only [digits,Nat.mul_add_div tpos,Nat.div_eq_of_lt (p.2 i).isLt,
      Nat.div_eq_of_lt (q.2 i).isLt,Nat.add_zero] using e
  · funext i; apply Fin.ext
    have e := congrArg (· % T) (nat_eq i)
    simpa only [digits,Nat.mul_add_mod,Nat.mod_eq_of_lt (p.2 i).isLt,Nat.mod_eq_of_lt (q.2 i).isLt] using e

set_option maxHeartbeats 900000 in
/-- A nonsingular integer minor over an arbitrary finite cyclic modulus.
Thickening each solution by T^n fine cells in modulus MT+1 makes the
matrix invertible there. No invertibility modulo M is required. -/
theorem modular_box (A : Matrix (Fin n) (Fin n) ℤ) (nonsingular : A.det ≠ 0)
    (c : Fin n → ℤ) (B : Fin n → Nat) :
    let hits := univ.filter fun x : Fin n → ZMod M =>
      ∀ i, (∑ j, (A i j:ZMod M)*x j)+(c i:ZMod M) ∈ signedBox M (B i)
    hits.card ≤ ∏ i, (2*(B i+rowNorm A i+1)+1) := by
  classical
  intro hits
  have lift (x : hits) (i : Fin n) : ∃ z w : ℤ, |z|≤B i ∧
      (∑ j, A i j*((x.val j).val:ℤ))+c i=z+(M:ℤ)*w := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp ((mem_filter.mp x.property).2 i)
    have same : (z:ZMod M) = (((∑ j, A i j*((x.val j).val:ℤ))+c i:ℤ):ZMod M) := by
      push_cast; simpa using eq
    obtain ⟨w,hw⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp same
    exact ⟨z,w,abs_le.mpr (mem_Icc.mp hz),by linarith⟩
  choose z w small lifts using lift
  let W := ∑ x : hits, ∑ i, (w x i).natAbs
  let T := A.det.natAbs*(W+1)
  let N := M*T+1
  have detpos : 0<A.det.natAbs := Int.natAbs_pos.mpr nonsingular
  have tp : 0<T := Nat.mul_pos detpos (by omega)
  have winds (x : hits) (i) : |w x i|≤(T:ℤ) := by
    have one := single_le_sum (s := univ) (f := fun j => (w x j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have all := single_le_sum (s := univ) (f := fun u : hits => ∑ j, (w u j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have coarse : W+1≤T := Nat.le_mul_of_pos_left _ detpos
    rw [← Int.natCast_natAbs]; exact_mod_cast (one.trans (all.trans (by omega : W≤T)))
  have coprime : A.det.natAbs.Coprime N := by
    have eq : N=1+(M*(W+1))*A.det.natAbs := by dsimp [N,T]; ring
    rw [eq,Nat.coprime_add_mul_right_right]; simp
  have unitNat := (ZMod.isUnit_iff_coprime _ _).mpr coprime
  have unit : IsUnit (A.det:ZMod N) := by
    cases hd : A.det with
    | ofNat d => simpa [hd] using unitNat
    | negSucc d =>
      have hd' : ((Int.negSucc d:ℤ):ZMod N) = -((d+1:Nat):ZMod N) := by simp
      rw [hd']; apply IsUnit.neg; simpa [hd] using unitNat
  let fine := fun p : (Fin n → ZMod M) × (Fin n → Fin T) => fun i =>
    (∑ j, (A i j:ZMod N)*(T*(p.1 j).val+(p.2 j).val))+(T:ZMod N)*c i
  let width (i) := B i+rowNorm A i+1
  let target := Fintype.piFinset (fun i => signedBox N (T*width i))
  have sourceMap : Set.MapsTo fine (↑(hits ×ˢ (univ : Finset (Fin n → Fin T)))) target := by
    rintro ⟨x,v⟩ hv
    let u : hits := ⟨x,(mem_product.mp hv).1⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    let delta : ℤ := ∑ j, A i j*(v j).val
    have boundDelta : |delta|≤(T:ℤ)*rowNorm A i := by
      calc
        _ ≤ ∑ j, |A i j*(v j).val| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (T:ℤ)*(A i j).natAbs := by
          apply sum_le_sum; intro j _
          rw [abs_mul,abs_of_nonneg (by positivity : 0≤((v j).val:ℤ)),Int.natCast_natAbs,mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (v j).isLt.le) (abs_nonneg _)
        _ = _ := by simp [rowNorm,mul_sum]
    let E : ℤ := T*z u i + delta - w u i
    have absE : |E|≤((T*width i:Nat):ℤ) := by
      calc
        _ ≤ |(T:ℤ)*z u i+delta|+|w u i| := by
          simpa only [E,sub_eq_add_neg,abs_neg] using abs_add_le ((T:ℤ)*z u i+delta) (-(w u i))
        _ ≤ |(T:ℤ)*z u i|+|delta|+|w u i| := add_le_add_left (abs_add_le ..) _
        _ ≤ _ := by
          rw [abs_mul,abs_of_nonneg (by positivity : 0≤(T:ℤ))]
          have zz := mul_le_mul_of_nonneg_left (small u i) (show 0≤(T:ℤ) by positivity)
          dsimp [width]; nlinarith [winds u i]
    have integers : (∑ j, A i j*((T:ℤ)*(x j).val+(v j).val))+(T:ℤ)*c i =
        E+(N:ℤ)*w u i := by
      have split : (∑ j, A i j*((T:ℤ)*(x j).val+(v j).val)) =
          T*(∑ j,A i j*((x j).val:ℤ))+delta := by
        rw [Finset.mul_sum]; dsimp [delta]; rw [← sum_add_distrib]
        apply sum_congr rfl; intro j _; ring
      rw [split]; have eq := lifts u i
      change (∑ j,A i j*((x j).val:ℤ))+c i = _ at eq
      dsimp [E,N]; linear_combination (T:ℤ)*eq
    have mapped := congrArg (Int.cast : ℤ → ZMod N) integers
    push_cast at mapped
    have eq : fine (x,v) i=(E:ZMod N) := by simpa only [fine,ZMod.natCast_self,zero_mul,add_zero] using mapped
    rw [eq]; exact mem_signedBox _ _ absE
  have count := card_le_card_of_injOn fine sourceMap (fine_inj tp A unit c).injOn
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at count
  have result : target.card ≤ (∏ i, (2*width i+1))*T^n := by
    rw [show target.card=∏ i, (signedBox N (T*width i)).card from Fintype.card_piFinset _]
    calc
      _ ≤ ∏ i, ((2*width i+1)*T) := by
        apply prod_le_prod; intro i _
        exact (signedBox_card _).trans (by nlinarith)
      _ = _ := by rw [prod_mul_distrib]; simp
  exact (Nat.mul_le_mul_right_iff (pow_pos tp n)).mp (count.trans result)

end Round4.ModularMinor
