import Arrow.Orders
import Arrow.Launch
import Quantitative.ActualInterval

namespace Arrow
open CoefficientTwoPrecision FiniteRoles PositiveParking
variable {k : ℕ} {C : Type}

def coord : Role k ≃ ZMod (k+1) := (finSuccEquiv k).symm

theorem coord_nat (l : Role k) : coord l = (roleIndex (l.map Fin.val):ZMod (k+1)) := by
  cases l with
  | none => simp [coord,roleIndex]; rfl
  | some i =>
    simp only [Option.map_some,roleIndex,coord]
    apply Fin.ext
    change i.val+1 = ZMod.val ((i.val+1:ℕ):ZMod (k+1))
    rw [ZMod.val_natCast_of_lt (by omega)]

@[simp] theorem coord_none : coord (none : Role k)=0 := by rw [coord_nat]; simp [roleIndex]
theorem coord_some (i : Fin k) : coord (some i)=((i.val+1:ℕ):ZMod (k+1)) := coord_nat _

def pos (A : Role k ≃ C) (x : C) := coord (A.symm x)

def state (A : Role k ≃ C) (z : ZMod (k+1)) : Role k ≃ C :=
  (coord.trans (Equiv.subRight z)).trans (coord.symm.trans A)

theorem label (A : Role k ≃ C) (z : ZMod (k+1)) (i : Role k) :
    pos A (state A z i)+z=coord i := by simp [state,pos]

theorem pos_inj (A : Role k ≃ C) : Function.Injective (pos A) := coord.injective.comp A.symm.injective

def partialState (hk : Sized k) (A : Role k ≃ C) (z : ZMod (k+1)) (b : Bool) (m : ℕ) :=
  FiniteRoles.execute ((order hk b).take m) (state A z)

theorem partial_label (hk : Sized k) (A : Role k ≃ C) (z : ZMod (k+1)) (b : Bool)
    (m : ℕ) (hm : m≤k) :
    pos A (partialState hk A z b m none)+z=(m:ZMod (k+1))*speed b ∧
    ∀ i : Fin k, pos A (partialState hk A z b m (some i))+z+
      (if visit k b i.val<m then (speed b:ZMod (k+1)) else 0)=coord (some i) := by
  induction m with
  | zero =>
    have base : partialState hk A z b 0=state A z := rfl
    simp [base,label]
  | succ m ih =>
    obtain ⟨mobile,fixed⟩ := ih (by omega)
    let j : Fin k := ⟨m,hm⟩
    let g := target hk b j
    have v : visit k b g.val=m := (visit_index hk b m hm).2
    have atg := fixed g
    rw [v,ite_eq_right (by omega),add_zero] at atg
    have step : partialState hk A z b (m+1)=update g (partialState hk A z b m) := by
      unfold partialState
      rw [List.take_succ_eq_append_getElem (by simpa using (show m<k from hm) : m<(order hk b).length),
        ActualInterval.finite_execute_append]
      have item : (order hk b)[m]'(by simpa using (show m<k from hm))=g := by simp [order,g,j]
      rw [item]; rfl
    rw [step]
    have numeral : coord (some g)=((m+1:ℕ):ZMod (k+1))*speed b := by
      rw [coord_some]; exact target_value hk b j
    constructor
    · rw [update_mobile,atg,numeral]
    intro i
    by_cases same : i=g
    · subst i
      rw [update_target,mobile,v,ite_eq_left (Nat.lt_succ_self _),numeral,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    · have ne : visit k b i.val≠m := by
        intro eq; apply same; apply Fin.ext
        have e := (index_visit hk b _ i.isLt).2
        rw [eq] at e
        exact e.symm
      simp only [update_other _ _ _ same,show (visit k b i.val<m+1)↔(visit k b i.val<m) by omega]
      exact fixed i

theorem full_label (hk : Sized k) (A : Role k ≃ C) (z : ZMod (k+1)) (b : Bool) :
    FiniteRoles.execute (order hk b) (state A z)=state A (z+speed b) := by
  obtain ⟨mobile,fixed⟩ := partial_label hk A z b k le_rfl
  rw [← List.take_of_length_le (length_order hk b).le]
  change partialState hk A z b k=_
  ext1 i
  apply pos_inj A
  apply add_right_cancel (b := z+speed b)
  rw [label,← add_assoc]
  cases i with
  | none =>
    rw [mobile,coord_none]
    have key : (k:ZMod (k+1))+1=0 := by simpa using (ZMod.natCast_self (k+1))
    rw [← add_one_mul,key,zero_mul]
  | some i =>
    have h := fixed i
    rw [ite_eq_left (index_visit hk b _ i.isLt).1] at h; exact h

end Arrow
