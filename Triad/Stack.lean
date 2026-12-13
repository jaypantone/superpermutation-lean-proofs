import Triad.Action
import Triad.LightCheck

/-! Simultaneous boards with a common mobile letter. Each section
has a slot for every possible prefix. Missing entries are filled by
formal pairs and never selected by the mask. -/
namespace Barrier
noncomputable section
open Timeline.Job Marker Triad
open scoped Classical
universe u v

structure Stack (α : Type u) (U : Type v) (s t : ℕ) where
  mobile : α
  pair : Box → U → Site s t → α × α
  light : Lights

namespace Stack
variable {α : Type u} {U : Type v} {s t : ℕ}
  (B : Stack α U s t) (tag : α → Tag s) (z : Box) (u : U)

def board : Board α s t := ⟨B.mobile,B.pair z u⟩
def valid := ∀ z u, (B.board z u).Ready tag
def paint : Paint U s t := fun a => (B.board z a.1).digit tag a.2

def turn (e : Lamp) (a : Site s t) : Stack α U s t :=
  ⟨(B.pair z u a).1,Function.update B.pair z
    (Function.update (B.pair z) u (Function.update (B.pair z u) a ((B.pair z u a).2,B.mobile))),
    raised B.light e⟩

def undo (e : Lamp) (a : Site s t) : Stack α U s t :=
  ⟨(B.pair z u a).2,Function.update B.pair z
    (Function.update (B.pair z) u (Function.update (B.pair z u) a (B.mobile,(B.pair z u a).1))),
    fun i => if i=e then B.light i-1 else B.light i⟩

variable (e : Lamp) (a : Site s t)

@[simp] theorem board_turn : (B.turn z u e a).board z u = (B.board z u).spin a := by
  simp [board,turn,Board.spin]

@[simp] theorem board_undo : (B.undo z u e a).board z u = (B.board z u).unspin a := by
  simp [board,undo,Board.unspin]

@[simp] theorem turn_undo : (B.turn z u e a).undo z u e a = B := by
  have f : (fun i => if i=e then raised B.light e i-1 else raised B.light e i) = B.light := by
    funext i
    by_cases q : i=e <;> simp [raised,q]
  simp [turn,undo,f]

@[simp] theorem undo_turn : (B.undo z u e a).turn z u e a = B := by
  have f : raised (fun i => if i=e then B.light i-1 else B.light i) e = B.light := by
    funext i
    by_cases q : i=e <;> simp [raised,q]
  simp [turn,undo,f]

theorem off_turn {w : Box} (ne : w≠z) : (B.turn z u e a).pair w=B.pair w := by
  simp [turn,ne]

theorem other_turn {v : U} (ne : v≠u) : (B.turn z u e a).pair z v=B.pair z v := by
  simp [turn,ne]

theorem paint_eq {C : Stack α U s t} (eq : B.pair z=C.pair z) :
    B.paint tag z=C.paint tag z := by
  funext i
  simp only [paint,Board.digit,Board.front,board,eq]

theorem off_paint {a : Site s t} {k : Pin U s t} (ne : k≠(u,a)) :
    B.paint tag z k=(B.turn z u e a).paint tag z k := by
  obtain ⟨v,i⟩ := k
  by_cases d : v=u
  · subst v
    change (B.board z u).digit tag i=((B.turn z u e a).board z u).digit tag i
    rw [board_turn]
    have nz : i≠a := fun c => ne (by rw [c])
    simp only [Board.digit,Board.front,Board.same _ _ _ nz]
  simp only [paint,Board.digit,Board.front,board,other_turn _ _ _ _ _ d]

variable {B tag z u e a}

theorem ready_congr {C : Stack α U s t} (eq : B.pair z u=C.pair z u)
    (h : (B.board z u).Ready tag) : (C.board z u).Ready tag := by
  intro i
  have t := h i
  simpa only [Board.Fit,Board.front,Board.rear,board,eq] using t

theorem valid_turn (h : B.valid tag) (ok : ((B.board z u).spin a).Ready tag)
    (e : Lamp) : (B.turn z u e a).valid tag := by
  intro w v
  by_cases d : w=z
  · subst w
    by_cases b : v=u
    · subst v
      rwa [board_turn]
    exact ready_congr (B.other_turn _ _ _ _ b).symm (h _ _)
  exact ready_congr (congrFun (B.off_turn _ _ _ _ d).symm v) (h _ _)

theorem valid_undo (h : B.valid tag) (ok : ((B.board z u).unspin a).Ready tag)
    (e : Lamp) : (B.undo z u e a).valid tag := by
  intro w v
  by_cases d : w=z
  · subst w
    by_cases b : v=u
    · subst v
      rwa [board_undo]
    exact ready_congr (B:=B) (by simp [undo,b]) (h _ _)
  exact ready_congr (B:=B) (by simp [undo,d]) (h _ _)

end Stack
end
end Barrier

