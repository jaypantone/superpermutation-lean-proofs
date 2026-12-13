import Triad.Column

/-! An after-hook checkpoint. D is the number of old letters left
until the next resident. The adjusted spacings subtract two from all
remaining gaps. -/
namespace Barrier.Lap
open Hooks

def lower (q : Queue) : Queue := q.map fun z => (z.1-2,z.2)
def raise (q : Queue) : Queue := q.map fun z => (z.1+2,z.2)
def roomy (q : Queue) := ∀ e∈q, 5≤e.1

@[simp] theorem lower_cons (n : ℕ) (x : U) (q : Queue) :
    lower ((n,x)::q)=(n-2,x)::lower q := rfl
@[simp] theorem raise_cons (n : ℕ) (x : U) (q : Queue) :
    raise ((n,x)::q)=(n+2,x)::raise q := rfl
@[simp] theorem lower_raise (q : Queue) : lower (raise q)=q := by
  simp [lower,raise,Function.comp_def]
@[simp] theorem people_raise (q : Queue) : people (raise q)=people q := by
  simp [people,raise,Function.comp_def]
@[simp] theorem len_raise (q : Queue) : (raise q).length=q.length := List.length_map _

theorem draw_raise (q : Queue) : draw (raise q)=draw q+2*q.length := by
  induction q with
  | nil => rfl
  | cons v q ih => cases v;simp [ih,Nat.mul_succ];omega

theorem ink_extra {q : Queue} {p k : ℕ} {f : Residue} {P : U → Prop}
    (e : (k+2)%4=p%4) (h : Ink 0 P f p q) : Ink 2 P f k (raise q) := by
  induction q generalizing p k with
  | nil => trivial
  | cons v q ih =>
    obtain ⟨n,x⟩ := v
    rw [raise_cons]
    exact ⟨fun u => (h.1 u).trans (dye_iff.mpr (by omega)),ih (by omega) h.2⟩

structure Id (α : Type) where
  x : U
  queue : Queue
  letters : List α
  deriving DecidableEq

variable {α : Type} {a : List α}

structure Mark (α : Type) where
  x : U
  y : U
  z : U
  A : List α
  B : List α
  rest : Packet α
  p : ℕ

namespace Mark
variable (M : Mark α)
def pkt : Packet α := (M.A,M.y)::(M.B,M.z)::M.rest
def id : Id α :=
  ⟨M.x,(M.A.length,M.y)::(M.B.length-2,M.z)::lower (shape M.rest),body M.pkt⟩
def here := names M.pkt

structure Good (a : List α) (M : Mark α) : Prop where
  first : 5≤M.A.length
  second : 7≤M.B.length
  sparse : Sparse M.rest
  size : M.rest.length=13
  offset : body M.pkt=a.rotate M.p
  avoid : M.x∉M.here
  full : ∀ i, i=M.x ∨ i∈M.here
  selected : Picked M.x 2 M.p (shape M.pkt)

def regular (j : ℕ) :=
  (M.A.drop j,M.y)::(M.B,M.z)::(M.rest++[(M.A.take j,M.x)])

def slide (j : ℕ) := M.p+j
def time (i : Time) := M.p+(M.A.length-1)+lead i
def localOld := M.A.drop (M.A.length-1) ++ M.B
def hook (i : Time) := seam ((M.localOld.drop (lead i)).take (across i))
    (M.A.take (M.A.length-1) ++ M.localOld.take (lead i))
    M.x M.y i
    ((M.localOld.drop (lead i+across i),M.z)::M.rest)

@[simp] theorem regular_body (j : ℕ) :
    body (M.regular j)=M.A.drop j++(M.B++body M.rest)++M.A.take j := by
  simp [body,regular]

theorem regular_emit (j : ℕ) :
    emit (M.regular j)=old (M.A.drop j)++tag M.y::(old M.B++tag M.z::
      (emit M.rest++old (M.A.take j)++[tag M.x])) := by simp [regular,emit]

end Mark
end Barrier.Lap

