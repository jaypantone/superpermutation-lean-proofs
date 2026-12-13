import Triad.Fibers
import Mathlib.Data.Fintype.Pi

/-! Count cyclic assignments of fifteen resident blocks. -/
namespace Barrier.Ext
noncomputable section
open Finset
open scoped Classical

abbrev J := Fin 15
abbrev Pattern (b : ℕ) := J → Fin b
def pairs := (univ : Finset (J × J)).filter fun ij => ij.1 < ij.2

set_option maxHeartbeats 2000000 in
theorem pair_count : pairs.card=105 := by decide +kernel

def apart (b i j : ℕ) :=
  (i+3≤j ∧ j+3≤i+b) ∨ (j+3≤i ∧ i+3≤j+b)

variable {b : ℕ}

def near (v : Fin b) := univ.filter fun w : Fin b => ¬apart b v.val w.val

theorem near_le (h : 3 ≤ b) (v : Fin b) : (near v).card ≤ 5 := by
  let f : Fin 5 → Fin b := fun t => ⟨(v.val+b+t.val-2)%b, Nat.mod_lt _ (by omega)⟩
  have incl : near v ⊆ univ.image f := by
    intro w m
    have bad := (mem_filter.mp m).2
    unfold apart at bad
    have aux (x : ℕ) (l : v.val+b ≤ x+2) (r : x≤v.val+b+2)
        (e : x%b=w.val) : w∈univ.image f := by
      refine mem_image.mpr ⟨⟨x+2-(v.val+b),by omega⟩,mem_univ _,Fin.ext ?_⟩
      change (v.val+b+(x+2-(v.val+b))-2)%b=w.val
      rwa [show v.val+b+(x+2-(v.val+b))-2=x by omega]
    by_cases l : v.val+b≤w.val+2
    · exact aux _ l (by omega) (Nat.mod_eq_of_lt w.isLt)
    by_cases r : w.val+b≤v.val+2
    · apply aux (w.val+b+b) (by omega) (by omega)
      rw [Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt w.isLt]
    apply aux (w.val+b) (by omega) (by omega)
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt w.isLt]
  exact (card_le_card incl).trans (card_image_le.trans (by simp))

def defective (b : ℕ) (ij : J × J) :=
  univ.filter fun p : Pattern b => p ij.2 ∈ near (p ij.1)

theorem one_pair (h : 3 ≤ b) {ij : J × J} (e : ij ∈ pairs) :
    (defective b ij).card*b ≤ 5*b^15 := by
  have ne := (mem_filter.mp e).2.ne
  let f : Pattern b × Fin b → Sigma (fun _ : Pattern b => Fin b) :=
    fun p => ⟨Function.update p.1 ij.2 p.2,p.1 ij.2⟩
  let S := defective b ij ×ˢ univ (α:=Fin b)
  let U := univ.sigma (fun p : Pattern b => near (p ij.1))
  have bound : S.card ≤ U.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨x,d⟩ p
      refine mem_sigma.mpr ⟨mem_univ _,?_⟩
      simpa only [f,Function.update_of_ne ne] using (mem_filter.mp (mem_product.mp p).1).2
    intro x _ y _ eq
    let g : Sigma (fun _ : Pattern b => Fin b) → Pattern b × Fin b :=
      fun p => (Function.update p.1 ij.2 p.2,p.1 ij.2)
    have ret (p : Pattern b × Fin b) : g (f p)=p := by simp [f,g]
    exact (ret x).symm.trans ((congrArg g eq).trans (ret y))
  simp only [S,U,card_product,card_sigma,card_univ,Fintype.card_fin] at bound
  refine bound.trans (le_trans (sum_le_sum (fun p _ => near_le h (p ij.1))) ?_)
  simp [Pattern,J,Nat.mul_comm]

end
end Barrier.Ext

