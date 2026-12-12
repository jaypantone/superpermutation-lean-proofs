import Quantitative.FiniteRoles
import Quantitative.CutExtraction
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision FiniteRoles Equiv Finset
variable {k : Nat}

def circlePerm (A : Role k ≃ Fin (k+1)) : Perm (Fin (k+1)) := (finSuccEquiv k).trans A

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


