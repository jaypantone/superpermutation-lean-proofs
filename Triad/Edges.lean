import Triad.Catalogue

/-! Lift entire sweeps. Two sweeps agreeing at a source coincide.
The end of a sweep also has a unique preimage. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}

namespace Catalogue.Kept

theorem live (h : Kept F R a o B i M J) (e : J.source P) : P.Live F R a o i M := by
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp e
  exact h.full.state m

variable (b : B.Regular R a.length)
include b
theorem simple (h : Kept F R a o B i M J) : J.simple :=
  Course.simple.down _ (b.simple _ _ _ h.matchPath)
theorem long (h : Kept F R a o B i M J) : 2≤J.path.length := by
  simpa [Course.map] using b.long _ _ _ h.matchPath
theorem order (h : Kept F R a o B i M J) : J.ordered :=
  Course.ordered.down _ (b.sorted _ _ _ h.matchPath)
theorem from_start (h : Kept F R a o B i M J) : J.source J.s :=
  List.mem_map.mpr (h.full.trail.first (by
    have := h.long b
    rintro e;rw [e] at this;contradiction))

theorem unique (n : a.Nodup) (h : Kept F R a o B i M J) (r : Kept F R a o B i M H)
    (p : J.map (Point.scan F i)=H.map (Point.scan F i))
    (z : Full.sameCut J.s J.path J.t H.s H.path H.t) : J=H := by
  have t : ((J.path.map Dart.s).map (Point.scan F i)).Nodup := by
    have d := b.simple _ _ _ h.matchPath
    simpa only [Course.simple,Course.map,List.map_map,Function.comp_def,Dart.map] using d
  obtain ⟨u,v,w⟩ := h.full.unique n r.full (congrArg Course.path p) t z
  cases J;cases H;congr

theorem same_source (n : a.Nodup) (h : Kept F R a o B i M J) (r : Kept F R a o B j N H)
    (p : J.source P) (q : H.source P) : i=j ∧ M=N ∧ J=H := by
  obtain ⟨rfl,rfl⟩ := (h.live p).unique (r.live q)
  refine ⟨rfl,rfl,h.unique b n r ?_ (.inr (.inr ⟨P,p,q⟩))⟩
  exact b.history _ _ _ _ _ h.matchPath r.matchPath (p.map _) (q.map _)

theorem same_end (n : a.Nodup) (h : Kept F R a o B i M J) (r : Kept F R a o B j N H)
    (e : J.t=H.t) : i=j ∧ M=N ∧ J=H := by
  have z := h.full.stop
  rw [e] at z
  obtain ⟨rfl,rfl⟩ := z.unique r.full.stop
  refine ⟨rfl,rfl,h.unique b n r ?_ (.inr (.inl e))⟩
  exact b.inverse _ _ _ _ h.matchPath r.matchPath (congrArg (Point.scan F i) e)

end Catalogue.Kept

structure Edge (α : Type) (g : ℕ) where
  track : ℕ
  mask : Mask g
  course : Course (Point α g) g

namespace Edge
def s (E : Edge α g) := E.course.s
def t (E : Edge α g) := E.course.t
def arrows (E : Edge α g) := E.course.path
def valid (F : Fleet α β) (R : Relays β g) (a : List α) (o : α) (B : Catalogue β g)
    (E : Edge α g) := Kept F R a o B E.track E.mask E.course

variable {E Y : Edge α g} (b : B.Regular R a.length) (n : a.Nodup)
include b n
theorem valid.same (h : valid F R a o B E) (r : valid F R a o B Y)
    (p : E.course.source P) (q : Y.course.source P) : E=Y := by
  obtain ⟨x,y,z⟩ := Kept.same_source b n h r p q
  cases E;cases Y;congr

theorem valid.start (h : valid F R a o B E) (r : valid F R a o B Y) (e : E.s=Y.s) : E=Y := by
  exact h.same b n r (Kept.from_start b h) (by rw [show E.course.s=Y.course.s from e]; exact Kept.from_start b r)

theorem valid.stop (h : valid F R a o B E) (r : valid F R a o B Y) (e : E.t=Y.t) : E=Y := by
  obtain ⟨x,y,z⟩ := Kept.same_end b n h r e
  cases E;cases Y;congr

end Edge
end
end Barrier.Lift

