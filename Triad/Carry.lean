import Mathlib.Data.Nat.Basic

/-! A triangular counter. b is the product of the radices of lower
chunks already updated, and A is the radix of the current chunk. -/
namespace Barrier.Clock

def stage (b x : ℕ) := (x+1)%b + b*(x/b)
def carry (b x : ℕ) := if x%b=0 then 1 else 0
def chunk (A b x : ℕ) := x/b%A

def change (A b x value : ℕ) :=
  x%b + b*(value + A*(x/b/A))

def add (A b x : ℕ) :=
  change A b x ((chunk A b x + carry b x)%A)

def sub (A b y : ℕ) :=
  change A b y ((chunk A b y + (A-carry b y))%A)

variable {b A i x y : ℕ}

theorem low (b x : ℕ) : stage b x%b=(x+1)%b := by simp [stage]

theorem high (pos : 0<b) (x : ℕ) : stage b x/b=x/b := by
  rw [stage,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.zero_add]

theorem carry_le (b x : ℕ) : carry b x ≤ 1 := by unfold carry; split <;> decide

theorem quotient (pos : 0<b) (x : ℕ) :
    (x+1)/b=x/b+carry b (stage b x) := by
  have e : x+1=x%b+1+b*(x/b) := by have := Nat.mod_add_div x b; omega
  have small := Nat.mod_lt x pos
  unfold carry
  rw [low,← Nat.mod_add_mod x b 1]
  rw [e,Nat.add_mul_div_left _ _ pos,Nat.add_comm]
  by_cases eq : x%b+1=b
  · rw [eq,Nat.mod_self,Nat.div_self pos,ite_eq_left (rfl : (0:ℕ)=0)]
  have lt : x%b+1<b := by omega
  rw [Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,ite_eq_right (show ¬ x%b+1=0 by omega)]

theorem step (pos : 0<b) (A x : ℕ) :
    add A b (stage b x) = stage (b*A) x := by
  unfold add change chunk
  rw [low,high pos,Nat.mod_add_mod,← quotient pos,stage,Nat.mod_mul (x:=x+1),
    ← Nat.div_div_eq_div_mul,Nat.left_distrib,Nat.mul_assoc,Nat.add_assoc]

theorem unchanged (A b x : ℕ) : change A b x (chunk A b x) = x := by
  unfold change chunk
  rw [Nat.mod_add_div,Nat.mod_add_div]

theorem stage_zero (x : ℕ) : stage 1 x=x := by simp [stage,Nat.mod_one]

theorem change_low (A b x v : ℕ) : change A b x v % b=x%b := by simp [change]

theorem change_high (pos : 0<b) (A x v : ℕ) : change A b x v / b=v+A*(x/b/A) := by
  rw [change,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.zero_add]

theorem compose (pos : 0<b) (x v w : ℕ) (hv : v<A) :
    change A b (change A b x v) w = change A b x w := by
  unfold change
  have a := Nat.zero_lt_of_lt hv
  rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt (Nat.mod_lt _ pos),Nat.zero_add,Nat.add_mul_div_left _ _ a,
    Nat.div_eq_of_lt hv,Nat.zero_add]

theorem chunk_change (pos : 0<b) (x v : ℕ) (hv : v<A) : chunk A b (change A b x v) = v := by
  rw [chunk,change_high pos,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]

theorem undo (pos : 0<b) (a : 0<A) (x : ℕ) : sub A b (add A b x) = x := by
  have h := Nat.mod_lt (chunk A b x+carry b x) a
  have e : carry b x + (A-carry b x)=A := by have := carry_le b x; omega
  unfold sub add
  rw [chunk_change pos _ _ h,compose pos _ _ _ h]
  have l (v : ℕ) : carry b (change A b x v)=carry b x := by unfold carry; rw [change_low]
  rw [l,Nat.mod_add_mod,Nat.add_assoc,e,Nat.add_mod_right,
    show chunk A b x%A = chunk A b x from Nat.mod_mod _ _,unchanged]

theorem redo (pos : 0<b) (a : 0<A) (x : ℕ) : add A b (sub A b x) = x := by
  have h := Nat.mod_lt (chunk A b x+(A-carry b x)) a
  have e : A-carry b x + carry b x=A := by have := carry_le b x; omega
  unfold add sub
  rw [chunk_change pos _ _ h,compose pos _ _ _ h]
  have l (v : ℕ) : carry b (change A b x v)=carry b x := by unfold carry; rw [change_low]
  rw [l,Nat.mod_add_mod,Nat.add_assoc,e,Nat.add_mod_right,
    show chunk A b x%A = chunk A b x from Nat.mod_mod _ _,unchanged]

end Barrier.Clock

