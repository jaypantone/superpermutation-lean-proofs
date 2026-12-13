import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

/-! Sixteen skew lines. Arithmetic in F₄ is written in a binary basis.
Only the additive groups are needed in the general arguments. -/
namespace Hooks
open scoped Fin.CommRing
abbrev F := Fin 2 × Fin 2
abbrev U := F × F
abbrev P := F × U

def bit (r : Fin 4) : F := (⟨r.val%2,by omega⟩,⟨r.val/2,by omega⟩)
def al : F := (0,1)
def prod (a b : F) : F :=
  (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1+a.2*b.2)
def op (u : U) : U := (prod al u.2,u.1+u.2)
def scale (t : F) (u : U) : U := (prod t u.1,prod t u.2)
def axis (u : U) (t : F) : P := (t,scale t (op u))
def pt (u : U) (t : F) : P := (0,u) + axis u t
def Lies (w : P) (u : U) : Prop := ∃ t, w = pt u t

set_option maxHeartbeats 2000000 in
theorem bit_laws : (∀ i j, bit i = bit j → i = j) ∧ (∀ i, bit (i+2) = bit i + al) := by
  decide +kernel
theorem self (u : F) : u+u=0 := by revert u;decide +kernel
theorem twice (u : U) : u+u=0 := Prod.ext (self _) (self _)
theorem dble (u : P) : u+u=0 := Prod.ext (self _) (twice _)

set_option maxHeartbeats 12000000 in
theorem binary : (∀ a b c, prod a (b+c) = prod a b + prod a c) ∧
    (∀ a b c, prod (a+b) c = prod a c + prod b c) ∧ (∀ a, prod 0 a = 0) := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem simple : ∀ t : F, ∀ u : U, scale t (op u) = u → u = 0 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem proper : ∀ t : F, ∀ u : U, t ≠ 0 → scale t (op u) = 0 → u = 0 := by
  decide +kernel

theorem axis_add (u : U) (t s : F) : axis u (t+s) = axis u t + axis u s := by
  exact Prod.ext rfl (Prod.ext (binary.2.1 _ _ _) (binary.2.1 _ _ _))

theorem axis_zero (u : U) : axis u 0 = 0 :=
  Prod.ext rfl (Prod.ext (binary.2.2 _) (binary.2.2 _))

theorem op_add (u v : U) : op (u+v) = op u + op v := by
  refine Prod.ext (binary.1 _ _ _) ?_
  change u.1+v.1+(u.2+v.2) = u.1+u.2+(v.1+v.2)
  abel

theorem scale_add (u v : U) (t : F) : scale t (u+v) = scale t u + scale t v :=
  Prod.ext (binary.1 _ _ _) (binary.1 _ _ _)
end Hooks

