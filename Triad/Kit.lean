import Triad.Stack
import Triad.Scan

/-! A concrete instance of the abstract device: fixed panels of
masked prefix blocks, a request-to-section map, shared mobile, shared
upper boxes and path lights. All commands choose an allowed section.
The command rule itself may be any function of the stated inputs. -/
namespace Barrier
noncomputable section
open Triad Timeline Timeline.Job Marker
open scoped Classical
universe u v w

structure Kit (α : Type u) (U : Type v) (C : Type w) (s t : ℕ) where
  tag : α → Tag s
  tray : Box → Panel U s t
  limit : ℕ → ℕ
  mono : Monotone limit
  band : ∀ z u a, (tray z).enabled u a →
    limit (z.height-1) ≤ a.level.val ∧ a.level.val < limit z.height
  choose : Job → C → ℕ → U
  valid : ∀ p c h, (tray (p.box h)).allowed (choose p c h)
  request : ℕ → Lights → Message → Message → Message → Message → C

namespace Kit
variable {α : Type u} {U : Type v} {C : Type w} {s t : ℕ} (B : Kit α U C s t)
abbrev State := {x : Stack α U s t // x.valid B.tag}

def which (p : Job) (h : ℕ) := lamp p (max (p.d+1) h)
theorem where_eq {p : Job} {h : ℕ} (lo : p.d≤h) : which p h = whereAt p h := by
  unfold which whereAt
  congr 1
  split <;> omega

def allow (p : Job) (c : C) (h : ℕ) :=
  (B.tray (p.box h)).enabled (B.choose p c h)

def boxBoard (p : Job) (c : C) (h : ℕ) (x : B.State) :=
  x.val.board (p.box h) (B.choose p c h)

def bank (p : Job) (x : B.State) (c : C) : Bank s t :=
  fun h => readBoard B.tag (B.allow p c h) (B.boxBoard p c h x)

def out (p : Job) (c : C) (h : ℕ) (x : B.State) :=
  emit B.tag (B.allow p c h) (B.boxBoard p c h x)

def back (p : Job) (c : C) (h : ℕ) (x : B.State) :=
  takeIn B.tag (B.allow p c h) (B.boxBoard p c h x)

def grade (x : B.State) (z : Box) := (B.tray z).grade (x.val.paint B.tag z)
def mass (x : B.State) (z : Box) := (B.tray z).mass (x.val.paint B.tag z)

def edge (p : Job) (c : C) (h : ℕ) (x y : B.State) :=
  ∃ a, B.out p c h x a ∧ y.val=x.val.turn (p.box h) (B.choose p c h) (which p h) a

def repaint (F : Paint U s t) (u : U) (a : Site s t) :=
  Function.update F (u,a) (down (F (u,a)))

def trial (p : Job) (c : C) (h : ℕ) (x : B.State) : Option ℕ :=
  if q : ∃ a, B.back p c h x a then
    some ((B.tray (p.box h)).grade
      (repaint (x.val.paint B.tag (p.box h)) (B.choose p c h) (Classical.choose q)))
  else none

def info (p : Job) (x : B.State) : Lights := fun e => if e.height≤p.d then x.val.light e else 0

def device (K : Arity) (H : ℕ) : Device B.State C Lights where
  grade := B.grade
  mass := B.mass
  edge := B.edge
  trial := B.trial
  info := B.info
  guess := guide K H
  request := B.request

theorem causal (K : Arity) (H : ℕ) : (B.device K H).Causal := fun _ => rfl

variable {B} {p : Job} {c : C} {h H : ℕ} {K : Arity} {x y z : B.State}

theorem forward_iff :
    (B.device K H).Fwd p c h x ↔ ∃ a, B.out p c h x a := by
  constructor
  · rintro ⟨_,a,e,_⟩
    exact ⟨_,e⟩
  rintro ⟨a,e⟩
  have v := (emit.spin (x.property _ _) e).1
  exact ⟨⟨_,Stack.valid_turn x.property v (which p h)⟩,a,e,rfl⟩

theorem backward_witness (e : B.edge p c h x y) :
    ∃ a, B.back p c h y a ∧ x.val=y.val.undo (p.box h) (B.choose p c h) (which p h) a := by
  obtain ⟨a,u,d⟩ := e
  refine ⟨a,?_,?_⟩
  · unfold back boxBoard
    rw [d,Stack.board_turn]
    exact (emit.spin (x.property _ _) u).2
  rw [d,Stack.turn_undo]

theorem backward_iff :
    (B.device K H).Bwd p c h y ↔ ∃ a, B.back p c h y a := by
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨i,m,_⟩ := backward_witness e
    exact ⟨i,m⟩
  rintro ⟨a,e⟩
  obtain ⟨v,u⟩ := takeIn.undo (y.property _ _) e
  refine ⟨⟨_,Stack.valid_undo y.property v (which p h)⟩,a,?_,?_⟩
  · simp only [out,boxBoard,Stack.board_undo]
    exact u
  exact (Stack.undo_turn _ _ _ _ _).symm

theorem single_out (m : B.edge p c h x y) (e : B.edge p c h x z) : y=z := by
  obtain ⟨i,d,f⟩ := m
  obtain ⟨j,t,r⟩ := e
  apply Subtype.ext
  rw [f,r,emit.unique d t]

theorem single_in (m : B.edge p c h x z) (e : B.edge p c h y z) : x=y := by
  obtain ⟨i,d,f⟩ := backward_witness m
  obtain ⟨j,t,r⟩ := backward_witness e
  apply Subtype.ext
  rw [f,r,takeIn.unique d t]

theorem positive (B : Kit α U C s t) (K : Arity) (H : ℕ) (x : B.State)
    (p : Job) (c : C) (h : ℕ) (ok : 1 ≤ B.grade x (p.box h)) :
    (B.device K H).Fwd p c h x ∧ (B.device K H).Bwd p c h x := by
  rw [forward_iff,backward_iff]
  obtain ⟨o,b⟩ := (B.tray (p.box h)).usable (x.val.paint B.tag (p.box h)) (B.choose p c h)
    (B.tag x.val.mobile) (B.valid p c h) ok
  exact ⟨emits_iff.mpr o,takes_iff.mpr b⟩

end Kit
end
end Barrier

