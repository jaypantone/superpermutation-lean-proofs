import Round4.CircleMatching
import Quantitative.CutExtraction
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision FiniteRoles Equiv Finset
variable {k : Nat}

def circlePerm (A : Role k ≃ Fin (k+1)) : Perm (Fin (k+1)) := (finSuccEquiv k).trans A

private theorem boundary_list (A : Role k ≃ Fin (k+1)) :
    reading [] (List.finRange k) A=List.ofFn (circlePerm A) := by
  rw [List.ofFn_eq_map,List.finRange_succ]; simp [reading,circlePerm,List.map_map,Function.comp_def]

private theorem rotated_sign {a b : Perm (Fin (k+1))} (odd : Odd (k+1))
    (eq : (List.ofFn a).IsRotated (List.ofFn b)) : Perm.sign a=Perm.sign b := by
  have rotate (π : Perm (Fin (k+1))) :
      (List.ofFn π).rotate 1=List.ofFn ((finRotate (k+1)).trans π) := by
    apply List.ext_getElem (by simp); intro i hi hj
    rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]; apply congrArg π; apply Fin.ext
    simp [finRotate_apply,Fin.add_def,Nat.add_mod_mod]
  have even : Even k := by obtain ⟨u,eq⟩ := odd; exact ⟨u,by omega⟩
  have sign : Perm.sign (finRotate (k+1))=1 := by rw [sign_finRotate]; simpa using even.neg_one_pow (α := ℤˣ)
  have step (t : Nat) : ∃ π : Perm (Fin (k+1)), (List.ofFn a).rotate t=List.ofFn π ∧ Perm.sign a=Perm.sign π := by
    induction t with
    | zero => exact ⟨a,by simp,rfl⟩
    | succ t ih =>
      obtain ⟨π,rep,s⟩ := ih
      refine ⟨(finRotate (k+1)).trans π,?_,?_⟩
      · rw [← List.rotate_rotate,rep,rotate]
      · rw [Perm.sign_trans,sign,mul_one]; exact s
  obtain ⟨t,h⟩ := eq; obtain ⟨π,rep,s⟩ := step t
  have id : π=b := Equiv.ext (congrFun (List.ofFn_injective (rep.symm.trans h)))
  exact id ▸ s

/-- Rotations of an odd role circle preserve parity, while exchanging
two different names reverses it. Fixing the mobile name picks a unique
linear representative of each retained circle. -/
theorem parity_separates (A B : Role k ≃ Fin (k+1)) (odd : Odd (k+1))
    (head : A none=B none) (sign : Perm.sign (circlePerm A)=Perm.sign (circlePerm B))
    (x y : Fin (k+1)) (ne : x≠y)
    (issue : EqualOrSwap x y (reading [] (List.finRange k) A) (reading [] (List.finRange k) B)) : A=B := by
  rcases issue with same|swapped
  · have nd : (reading [] (List.finRange k) A).Nodup := by
      rw [boundary_list,List.ofFn_eq_map]; exact (List.nodup_finRange _).map (circlePerm A).injective
    have eq := CutExtraction.isRotated_same_head_eq _ _ nd same (by simp [reading,head])
    rw [boundary_list,boundary_list] at eq
    have funEq := List.ofFn_injective eq
    ext1 role; obtain ⟨i,rfl⟩ := (finSuccEquiv k).surjective role
    exact congrFun funEq i
  · rw [boundary_list,boundary_list,List.map_ofFn] at swapped
    have h := rotated_sign (a := (circlePerm A).trans (Equiv.swap x y)) odd swapped
    rw [Perm.sign_trans,Perm.sign_swap ne,← sign] at h
    have bad : (-1:ℤˣ)=1 := mul_right_cancel (b := Perm.sign (circlePerm A)) (h.trans (one_mul _).symm)
    exact False.elim (by norm_num at bad)

def axis (σ : Perm (Fin k)) : Role k ≃ Fin (k+1) := (Equiv.optionCongr σ).trans (finSuccEquiv k).symm

theorem axis_injective : Function.Injective (@axis k) := by
  intro σ τ eq; ext1 i
  have h := congrArg (fun e : Role k ≃ Fin (k+1) => finSuccEquiv k (e (some i))) eq
  simpa [axis] using h

@[simp] theorem axis_mobile (σ : Perm (Fin k)) : axis σ none=0 := by simp [axis]

/-- At least half of the k! anchored readings have one sign. Either
parity class works in the separation theorem. -/
theorem common_parity_axes (k : Nat) :
    ∃ E : Finset (Perm (Fin k)), k.factorial≤2*E.card ∧
      ∀ σ∈E, ∀ τ∈E, Perm.sign (circlePerm (axis σ))=Perm.sign (circlePerm (axis τ)) := by
  classical
  let E := univ.filter (fun σ : Perm (Fin k) => Perm.sign (circlePerm (axis σ))=1)
  have card : E.card+Eᶜ.card=k.factorial := by rw [add_comm,card_compl_add_card,Fintype.card_perm,Fintype.card_fin]
  by_cases larger : Eᶜ.card≤E.card
  · exact ⟨E,by omega,fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm⟩
  · have sign (σ) (mem : σ∈Eᶜ) : Perm.sign (circlePerm (axis σ))= -1 :=
      (Int.units_eq_one_or _).resolve_left (fun e => (mem_compl.mp mem) (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact ⟨Eᶜ,by omega,fun _ h _ h' => (sign _ h).trans (sign _ h').symm⟩

end Round4.PeriodicRepair

