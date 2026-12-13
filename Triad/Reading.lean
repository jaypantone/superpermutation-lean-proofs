import Triad.PacketCut
import Triad.Ink

/-! Read the principal letter from any rotation of an ordinary
presentation. The rank of the first old letter supplies the origin.
It suffices to recover this rank modulo two. -/
namespace Barrier.Lap
open Hooks
variable {α : Type} {a : List α} {x y : U} {q r u v : Packet α} {p l : ℕ}

structure Base (a : List α) : Prop where
  distinct : a.Nodup
  long : 0 < a.length
  multiple : a.length%4=0

theorem Base.rank (b : Base a) (e : a.rotate p=a.rotate l) : p%4=l%4 := by
  have k := b.distinct.rotate_congr (List.length_pos_iff.mp b.long) p l e
  have h : 4∣a.length := Nat.dvd_of_mod_eq_zero b.multiple
  rw [← Nat.mod_mod_of_dvd p h,← Nat.mod_mod_of_dvd l h,k]

structure On (a : List α) (p : ℕ) (q : Packet α) : Prop where
  old : body q=a.rotate p
  count : q.length=16
  complete : ∀ i, i ∈ names q

theorem On.turn (h : On a p (u++v)) : On a (p+(body u).length) (v++u) := by
  refine ⟨?_,?_,?_⟩
  · rw [body_sum,← List.rotate_rotate,← h.old,body_sum,List.rotate_append_length_eq]
  · have := h.count
    rw [List.length_append] at this ⊢
    omega
  intro i
  have z := h.complete i
  rw [names_sum,List.mem_append] at z ⊢
  exact z.symm

theorem On.weight (h : On a p q) (b : Base a) : wt 2 (shape q)%4=0 := by
  rw [wt,draw_shape,h.old,List.length_rotate,shape_length,h.count]
  have := b.multiple
  omega

theorem On.origin (h : On a p q) (b : Base a) (g : On a l q) :
    p%4=l%4 := b.rank (h.old.symm.trans g.old)

theorem On.picked (h : On a p q) (b : Base a) (g : On a l r)
    (e : List.IsRotated (emit q) (emit r)) (f : Picked x 2 p (shape q)) :
    Picked x 2 l (shape r) := by
  obtain ⟨u,v,rfl,rfl⟩ := rotated e
  have w := h.weight b
  have o := h.turn.origin b g
  rw [shape_sum] at f w ⊢
  apply (f.turn w).parity
  rw [wt,draw_shape]
  omega

theorem Picked.unique (h : Picked x 2 p (shape q)) (g : Picked y 2 p (shape q))
    (b : On a p q) : x=y := by
  obtain ⟨f,m,c⟩ := h
  obtain ⟨d,n,z⟩ := g
  by_contra ne
  exact (recognize m ne (fun i hi hj =>
    c.agree z (by rw [people_shape];exact b.complete _) hi hj)).1 n

theorem reading (b : Base a) (h : On a p q) (g : On a l r)
    (e : List.IsRotated (emit q) (emit r))
    (f : Picked x 2 p (shape q)) (d : Picked y 2 l (shape r)) : x=y :=
  (h.picked b g e f).unique d g

end Barrier.Lap

