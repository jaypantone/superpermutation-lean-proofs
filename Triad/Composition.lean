import Triad.AtMode

/-! Conditioning on the counts of each category incurs only a
polynomial loss. Each fixed tagged list has the same mass. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Nat
variable {a b g n A i j k : ℕ}

variable {s : ℕ} {r : Rates}

structure Composition (r : Rates) (g A b n : ℕ) : Prop where
  size : g+A+b=n
  pos : 0<g
  first : r.x=(g:ℝ)/n
  second : r.y=(A:ℝ)/n
  third : r.z=(b:ℝ)/n

theorem composition (e : g+A+b=n) (h : 0<g) :
    ∃ r, Composition r g A b n := by
  have p : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have t : (g:ℝ)+A+b=n := by exact_mod_cast e
  have v : (g:ℝ)/n+A/n+b/n=1 := by rw [←add_div,←add_div,t,div_self p.ne']
  exact ⟨⟨_,_,_,by positivity,by positivity,by positivity,v⟩,e,h,rfl,rfl,rfl⟩

def mass (r : Rates) (g A b s : ℕ) := r.x^g*(r.y/3^s)^A*r.z^b
def orderings (g A b : ℕ) := g.factorial*A.factorial*b.factorial

namespace Composition
variable (h : Composition r g A b n)
include h

theorem alphabet : 0<n := by have := h.pos; have := h.size;omega

theorem reweight (s : ℕ) :
    mass r g A b s*(3^s)^A*((n:ℝ)^n)=(g:ℝ)^g*A^A*b^b := by
  have p := h.alphabet
  rw [mass,h.first,h.second,h.third]
  have t : (n:ℝ)^n=(n:ℝ)^g*(n:ℝ)^A*(n:ℝ)^b := by
    rw [←pow_add,←pow_add,h.size]
  rw [t,div_pow,div_pow,div_pow,div_pow]
  field_simp

theorem positive (s : ℕ) : 0<mass r g A b s := by
  have v (i : ℕ) : 0<(i:ℝ)^i := by cases i with
    | zero => norm_num
    | succ i => positivity
  have q : 0<mass r g A b s*(3^s)^A*((n:ℝ)^n) := by
    rw [h.reweight];exact mul_pos (mul_pos (v _) (v _)) (v _)
  exact pos_of_mul_pos_left (pos_of_mul_pos_left q (by positivity)) (by positivity)

theorem penalty (s : ℕ) :
    (orderings g A b:ℝ)≤((n:ℝ)+1)^2*n.factorial*mass r g A b s*(3^s)^A := by
  have p := h.alphabet
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(n:ℝ)^n)
  rw [mul_assoc _ (((3:ℝ)^s)^A),mul_assoc _ (mass r g A b s),←mul_assoc (mass _ _ _ _ _),
    h.reweight]
  simp only [mul_assoc]
  unfold orderings
  push_cast
  simp only [mul_assoc]
  have u := multinomial h.size
  simp only [mul_assoc] at u
  exact_mod_cast u

end Composition
end
end Barrier.Sampling

