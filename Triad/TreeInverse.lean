import Triad.Execution

/-! The tree part of two-sided inversion, with the online rule
expressed solely in terms of the messages generated on forward steps. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
universe u v w

namespace Device
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n i q : ℕ} {f : ℕ → Job}
  {time : ℕ} {v : ℕ → Virtual W Entry} {x y : Virtual W Entry}

def Origin (D : Device W C A) (H : ℕ) (f : ℕ → Job) (time n : ℕ)
    (x y : Virtual W Entry) :=
  (∀ z : Box, Device.Required f H n z → 8 ≤ D.grade x.raw z) ∧
  ∃ v, v 0 = x ∧ v n = y ∧ D.Online H f time v n

theorem Online.trace (run : D.Online H f time v n)
    (L : D.Laws K H) (a : Walk K H n f) (root : Root H f)
    (top : ∀ z : Box, Device.Required f H n z → 8 ≤ D.grade (v 0).raw z) :
    D.Trace H f time v K n (D.actual H f time v) where
  law := L
  walk := a
  root := root
  cap := top
  choice _ _ := Or.inr rfl
  step q l := ⟨run.cut q (by omega),run.cut _ l,run.record _ l,run.fire _ l⟩

theorem Laws.decode (L : D.Laws K H) (a : Walk K H n f) (root : Root H f) :
    D.Origin H f time n x y ↔ (D.program H f time).Path n x y ∧
      (∀ z : Box, Device.Required f H n z → 8 ≤ D.grade x.raw z) := by
  constructor
  · rintro ⟨top,v,rfl,rfl,run⟩
    exact ⟨(run.trace L a root top).path le_rfl,top⟩
  rintro ⟨path,top⟩
  obtain ⟨v,e,b,steps⟩ := path.list
  have T : D.Trace H f time v K n (D.cmd H f time v) := by
    refine ⟨L,a,root,?_,fun _ _ => Or.inl rfl,by rwa [e]⟩
    intro q l
    obtain ⟨u,w,r,m⟩ := steps q l
    refine ⟨u,w,r,?_⟩
    unfold cmd
    rw [r]
    exact m
  exact ⟨top,v,e,b,T.online⟩

theorem Laws.unique (L : D.Laws K H) (a : Walk K H n f) (root : Root H f)
    {z : Virtual W Entry} (b : D.Origin H f time n x y) (c : D.Origin H f time n z y) :
    x = z := by
  have loc := fun i (l : i<n) => Controller.locally (L.good a l)
    (fun _ h => L.good a (by omega)) (L.stable time a root l)
  obtain ⟨v,_,u⟩ := (D.program H f time).backwards n loc y (by
    obtain ⟨_,t,_,rfl,run⟩ := b
    exact run.cut _ le_rfl)
  exact (u x ((L.decode a root).mp b).1).trans (u z ((L.decode a root).mp c).1).symm

theorem Laws.cover (L : D.Laws K H) (a : Walk K H n f) (root : Root H f)
    (time : ℕ) (y : Virtual W Entry) (cut : (D.layout H f).Cut n y.raw)
    (cap : ∀ z : Box, Device.Required f H n z → 9 ≤ D.grade y.raw z) :
    ∃! x, D.Origin H f time n x y := by
  obtain ⟨x,p,_⟩ := L.reach time a root y cut cap
  have h := (L.decode a root).mpr p
  exact ⟨x,h,fun _ u => L.unique a root u h⟩

theorem Laws.deterministic (L : D.Laws K H) (a : Walk K H n f) (root : Root H f)
    {z : Virtual W Entry} (b : D.Origin H f time n x y) (c : D.Origin H f time n x z) :
    y = z :=
  (D.program H f time).forwards n
    (fun _ l => Controller.locally (L.good a l)
      (fun _ _ => L.good a (by omega)) (L.stable time a root l))
    ((L.decode a root).mp b).1 ((L.decode a root).mp c).1

end Device
end
end Barrier

