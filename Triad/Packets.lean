import Triad.Selector
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Induction

/-! Linear presentations ending at a fresh letter. Each chunk holds
the old letters up to one fresh letter, then that letter. -/
namespace Barrier.Lap
open Hooks
abbrev Letter (α : Type) := α ⊕ U
abbrev Chunk (α : Type) := List α × U
abbrev Packet (α : Type) := List (Chunk α)
abbrev Code := ℕ × U
abbrev Queue := List Code

variable {α : Type}
def old (w : List α) : List (Letter α) := w.map .inl
def tag (u : U) : Letter α := .inr u
def body (q : Packet α) := q.flatMap Prod.fst
def names (q : Packet α) := q.map Prod.snd
def shape (q : Packet α) : Queue := q.map fun z => (z.1.length,z.2)
def emit (q : Packet α) := q.flatMap (fun z => old z.1++[tag z.2])
def draw (q : Queue) := (q.map Prod.fst).sum
def people (q : Queue) := q.map Prod.snd

variable {v w : List α} {q r : Packet α}
@[simp] theorem old_sum (v w : List α) : old (v++w)=old v++old w := List.map_append
@[simp] theorem body_sum (q r : Packet α) : body (q++r)=body q++body r := List.flatMap_append
@[simp] theorem shape_sum (q r : Packet α) : shape (q++r)=shape q++shape r := List.map_append
@[simp] theorem names_sum (q r : Packet α) : names (q++r)=names q++names r := List.map_append
@[simp] theorem emit_sum (q r : Packet α) : emit (q++r)=emit q++emit r := List.flatMap_append
@[simp] theorem draw_sum (q r : Queue) : draw (q++r)=draw q+draw r := by simp [draw]
@[simp] theorem people_sum (q r : Queue) : people (q++r)=people q++people r := List.map_append
@[simp] theorem body_cons (v : List α) (x : U) (q : Packet α) :
    body ((v,x)::q)=v++body q := rfl
@[simp] theorem shape_cons (v : List α) (x : U) (q : Packet α) :
    shape ((v,x)::q)=(v.length,x)::shape q := rfl
@[simp] theorem names_cons (v : List α) (x : U) (q : Packet α) :
    names ((v,x)::q)=x::names q := rfl
@[simp] theorem emit_cons (v : List α) (x : U) (q : Packet α) :
    emit ((v,x)::q)=old v++tag x::emit q := by simp [emit]
@[simp] theorem draw_cons (n : ℕ) (x : U) (q : Queue) : draw ((n,x)::q)=n+draw q := rfl
@[simp] theorem people_cons (n : ℕ) (x : U) (q : Queue) : people ((n,x)::q)=x::people q := rfl
@[simp] theorem draw_shape (q : Packet α) : draw (shape q)=(body q).length := by
  induction q with
  | nil => rfl
  | cons p q ih => cases p; simp [ih]
@[simp] theorem people_shape (q : Packet α) : people (shape q)=names q := by
  simp [people,shape,names,Function.comp_def]
@[simp] theorem shape_length (q : Packet α) : (shape q).length=q.length := List.length_map _
@[simp] theorem names_length (q : Packet α) : (names q).length=q.length := List.length_map _
@[simp] theorem people_length (q : Queue) : (people q).length=q.length := List.length_map _

theorem old_split {x y : U} {t s : List (Letter α)}
    (e : old v++tag x::t=old w++tag y::s) : v=w ∧ x=y ∧ t=s := by
  induction v generalizing w with
  | nil => cases w <;> simp [old,tag] at e ⊢;exact e
  | cons a v ih =>
    cases w with
    | nil => simp [old,tag] at e
    | cons b w =>
      obtain ⟨h,g⟩ := List.cons.inj e
      obtain ⟨rfl,rfl,rfl⟩ := ih g
      exact ⟨by rw [Sum.inl.inj h],rfl,rfl⟩

theorem emit_injective (e : emit q=emit r) : q=r := by
  induction q generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons p r => cases p; simp [emit] at e
  | cons p q ih =>
    cases p
    cases r with
    | nil => simp [emit] at e
    | cons u r =>
      cases u
      rw [emit_cons,emit_cons] at e
      obtain ⟨rfl,rfl,m⟩ := old_split e
      rw [ih m]

theorem decode (q : Queue) (w : List α) (e : draw q=w.length) :
    ∃ z : Packet α, shape z=q ∧ body z=w := by
  induction q generalizing w with
  | nil =>
    have w0 : w.length=0 := e.symm
    exact ⟨[],rfl,(List.length_eq_zero_iff.mp w0).symm⟩
  | cons p q ih =>
    obtain ⟨d,x⟩ := p
    rw [draw_cons] at e
    obtain ⟨u,v,k⟩ := ih (w.drop d) (by rw [List.length_drop];omega)
    exact ⟨(w.take d,x)::u,by simp [v,Nat.min_eq_left (by omega : d≤w.length)],by simp [k]⟩

end Barrier.Lap

