import Triad.BoxOrder

/-! A finite set of active sections with a consecutive depth band
at each height. Every requested raw gap is actually allocated. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

def band (m : Width) (z : Box) (i : ℕ) := m (z.height-1)≤ i ∧ i<m z.height

structure Manifest (U : Type) (g s t : ℕ) where
  S : Finset (Patch U s t)
  live : Box → U → Prop
  allow : Box → U → Prop
  m : Width
  mono : Monotone m
  width : 0<t
  sites : ∀ z u l, (z,u,l)∈S ↔ live z u ∧ band m z l.1.level.val
  cost : ℕ → ℕ
  pos : ∀ h, 0<cost h
  fits : s*t+∑ r∈S, cost r.1.height≤g

namespace Manifest
variable {U : Type} {g s t i j k h : ℕ} {x y z : Box} {u v : U}
  {a b : Fin g} {l m : Site s t} {S : Finset (Patch U s t)}
  {n : Patch U s t → ℕ} {f : Flags g} {r q : Patch U s t} {p w : Job}
variable {R : Manifest U g s t}

def length (R : Manifest U g s t) (r : Patch U s t) := R.cost r.1.height

def plot (R : Manifest U g s t) : Plot U g s t where
  raw := tiles R.S (origin R.S) R.length (s*t) g
  disjoint _ _ _ p q := apart p q
  allowed := R.allow
  limit := R.m
  mono := R.mono
  band z u i _ e := ((R.sites z u i).mp (tiles_mem.mp e).1).2
  width := R.width

theorem full (e : R.live z u) (t : band R.m z l.1.level.val) :
    (R.plot.raw (z,u,l)).card=R.cost z.height :=
  exact_size (n:=R.length) R.fits ((R.sites z u l).mpr ⟨e,t⟩)

theorem member (e : a∈R.plot.raw (z,u,l)) :
    R.live z u ∧ band R.m z l.1.level.val := (R.sites z u l).mp (tiles_mem.mp e).1

theorem by_box (p : a∈R.plot.raw r) (q' : b∈R.plot.raw q) (e : prior r.1 q.1) : a<b :=
  ordered p q' (earlier_box (tiles_mem.mp p).1 e)

theorem by_site (p : a∈R.plot.raw (z,u,l)) (q : b∈R.plot.raw (z,v,m)) (e : index l < index m) : a<b :=
  ordered p q (earlier_index e)

def arena (R : Manifest U g s t) : Arena where
  inside z a := z.kind<4 ∧ ∃ u l b, b∈R.plot.raw (z,u,l) ∧ b.val=a
  ordered := by
    rintro p w h k a b e t ⟨j,u,l,i,x,rfl⟩ ⟨j',v,m,r,y,rfl⟩ q
    apply by_box x y
    change prior (p.box h) (w.box k)
    rw [prior,ite_eq_left j,ite_eq_left j',key_eq e,key_eq t]
    exact q

theorem final (e : a∈R.plot.raw (z,u,l)) (h : 4≤z.kind) : R.arena.Final a.val := by
  rintro p i _ _ ⟨r,v,m,b,t,rfl⟩
  apply by_box t e
  change prior (p.box i) z
  rw [prior,ite_eq_left r,ite_eq_right (not_lt.mpr h)]
  trivial

theorem after (e : a∈R.plot.raw (z,u,l)) (d : b∈R.plot.raw (y,v,m))
    (h : 4≤z.kind) (k : z.kind<y.kind) : a<b := by
  apply by_box e d
  change prior z y
  rw [prior,ite_eq_right (not_lt.mpr h)];exact k

end Manifest
end
end Barrier.Lift.Layout

