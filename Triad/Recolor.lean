import Triad.Physical
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel

namespace Triad.Board
noncomputable section
open Classical
open scoped Fin.CommRing

variable {s t : ℕ} {α : Type*}

structure Owners (B : Board α s t) where
  atLetter : α → Option (Site s t)
  mobile : atLetter B.mobile = none
  front : ∀ a, atLetter (B.pair a).1 = some a
  rear : ∀ a, atLetter (B.pair a).2 = some a

namespace Owners
variable {B : Board α s t} (O : Owners B)

def push (x : Tag s) (d : Path s t) : Option (Site s t) → Fin s → Color
 | none, _ => 0
 | some a, r =>
     if a.1 = key x r then d r a.2 else 0

def paint (tag : α → Tag s) (P : Path s t) (m : α) (r : Fin s) : Color :=
  tag m r + push (tag B.mobile) (P - B.path tag) (O.atLetter m) r

theorem bare (tag : α → Tag s) (P : Path s t) (m : α) (h : O.atLetter m = none) :
    O.paint tag P m = tag m := by
  funext r
  simp [paint,h,push]

@[simp] theorem mobile_fixed (tag : α → Tag s) (P : Path s t) :
    O.paint tag P B.mobile = tag B.mobile := O.bare _ _ _ O.mobile

theorem earlier_fixed (tag : α → Tag s) (P : Path s t) (m : α)
    (a : Site s t) (h : O.atLetter m = some a) (l : Fin s) (hl : l ≠ a.1.level) :
    O.paint tag P m l = tag m l := by
  have ne : a.1 ≠ key (tag B.mobile) l :=
    fun u => hl (congrArg Block.level u.symm)
  simp [paint,h,push,ne]

theorem paint_ready (tag : α → Tag s) (P : Path s t)
    (h : B.Ready tag) : B.Ready (O.paint tag P) := by
  intro a
  obtain ⟨u,v,b⟩ := h a
  refine ⟨Eq.trans (key_eq _ ?_) u,Eq.trans (key_eq _ ?_) v,?_⟩
  · intro l hl
    exact O.earlier_fixed tag P _ a (O.front a) l hl.ne
  · intro l hl
    exact O.earlier_fixed tag P _ a (O.rear a) l hl.ne
  · unfold Board.rear Board.front at b ⊢
    rw [paint,paint,O.front,O.rear,b]
    unfold up
    abel

@[simp] theorem painted (tag : α → Tag s) (P : Path s t) :
    B.path (O.paint tag P) = P := by
  funext r j
  unfold path digit Board.front
  rw [mobile_fixed,paint,O.front]
  simp only [push,Pi.sub_apply]
  unfold path digit Board.front key
  dsimp
  rw [ite_eq_left rfl]
  exact (show ∀ a b, down (a + (b - down a)) = b by decide) _ _

@[simp] theorem paint_back (tag : α → Tag s) (P : Path s t) :
    O.paint (O.paint tag P) (B.path tag) = tag := by
  funext m r
  rw [paint,mobile_fixed,painted,paint]
  cases O.atLetter m with
  | none => simp [push]
  | some a =>
    simp only [push,Pi.sub_apply]
    split <;> abel

end Owners
end
end Triad.Board
