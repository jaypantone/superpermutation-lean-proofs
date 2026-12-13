import Triad.Trials

namespace Triad.Board
noncomputable section
open Classical Finset
variable {α : Type*} {s M : ℕ}
variable (T : Board α s M)

def readPair (a : Site s M) (f : α → Tag s) := (T.front f a,T.rear f a)
def repaint (a : Site s M) (f : α → Tag s) (z : Tag s × Tag s) :=
  Function.update (Function.update f (T.pair a).1 z.1) (T.pair a).2 z.2

theorem separate_arms (h : T.Separate) (a : Site s M) :
    (T.pair a).1 ≠ (T.pair a).2 := by
  intro e
  have eq : (a,false) = (a,true) := h.inj e
  cases eq

def dye (h : T.Separate) (b : Block s) : Trials (α → Tag s) (Fin M) (Tag s × Tag s) where
  observe i := T.readPair (b,i)
  put i := T.repaint (b,i)
  same i f d := by
    simp [readPair,front,rear,repaint,T.separate_arms h]
  other i j ne f d := by
    have n (r l : Bool) : arm T ((b,i),r) ≠ arm T ((b,j),l) :=
      fun e => ne (congrArg (fun v => v.1.2) (h.inj e))
    have p : (T.pair (b,i)).1 ≠ (T.pair (b,j)).1 := n false false
    have q : (T.pair (b,i)).1 ≠ (T.pair (b,j)).2 := n false true
    have r : (T.pair (b,i)).2 ≠ (T.pair (b,j)).1 := n true false
    have l : (T.pair (b,i)).2 ≠ (T.pair (b,j)).2 := n true true
    simp [readPair,repaint,front,rear,p,q,r,l]
  back i f d := by
    funext x
    by_cases e : x = (T.pair (b,i)).2
    · simp [readPair,repaint,front,rear,e]
    by_cases a : x = (T.pair (b,i)).1
    · simp [readPair,repaint,front,rear,a,T.separate_arms h]
    simp [readPair,repaint,front,rear,e,a]

def perfect (b : Block s) : Tag s × Tag s :=
  (b.name,Function.update b.name b.level (up (b.name b.level)))

theorem name_id (b : Block s) : key b.name b.level = b := by
  rcases b with ⟨l,z,pad⟩
  unfold key
  congr 1
  funext j
  dsimp
  split
  · rfl
  · exact (pad j (le_of_not_gt (by assumption))).symm

theorem fit_perfect (f : α → Tag s) (a : Site s M) (h : T.readPair a f = perfect a.1) :
    T.Fit f a := by
  unfold Fit
  obtain ⟨x,y⟩ := Prod.mk.inj h
  rw [x,y]
  refine ⟨name_id _,Eq.trans (key_eq _ ?_) (name_id _),Function.update_self _ _ _⟩
  exact fun _ e => Function.update_of_ne e.ne _ _

end
end Triad.Board

