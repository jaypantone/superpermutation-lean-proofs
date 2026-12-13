import Triad.ParcelCost

/-! A single budget on heights now suffices for a certified placement.
Each advertised subblock has its specified number of raw positions. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}
variable {m : Width} {l : Site s t} {r : Patch Display s t} {cost : ℕ → ℕ}

structure Room (K : Arity) (c : Config) (d b m : Width) (g t n i : ℕ) : Prop where
  dims : Sized K c d b
  size : ∀ h, 1≤h → h≤c.H → h+2≤d h
  clock : n^6≤c.A^c.k
  mono : Monotone m
  lower : ∀ h, 1≤h → h≤c.H → m h≤b h
  width : 0<t
  trials : ∀ h, 1≤h → h≤c.H → t≤3^m h
  budget : m c.H*t+(i+1)^4*(∑ h∈Icc 1 c.H, (edges K c.H h).card*3^(22*b h))≤g

namespace Room
variable (a : Room K c d b m g t n i)

def mapOut : Manifest Display g (m c.H) t where
  S := parcels K c d b m (m c.H) t
  live z u := z∈boxes K c.H b ∧ u∈sections K c d b z
  allow := Wiring.allowed (stock K c) d
  m := m
  mono := a.mono
  width := a.width
  sites _ _ _ := parcel_iff
  cost := costAt m i
  pos _ := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  fits := (Nat.add_le_add_left (total_cost a.dims a.lower a.trials) _).trans a.budget

theorem built : Install a.mapOut K c d b :=
  ⟨a.dims,rfl,fun _ _ p => (section_iff a.dims).mp p.2⟩

def P := a.mapOut.plot

theorem equipment : Equipped a.built.mount d b n := a.built.equipped a.size a.clock

theorem raw {l : Site (m c.H) t} (h : z∈boxes K c.H b) (q : u∈sections K c d b z)
    (r : band m z l.1.level.val) : (a.P.raw (z,u,l)).card=costAt m i z.height :=
  a.mapOut.full ⟨h,q⟩ r

theorem exact {l : Site (m c.H) t} {j : Fin g} (e : j∈a.P.raw (z,u,l)) :
    z∈boxes K c.H b ∧ u∈sections K c d b z ∧ band m z l.1.level.val := by
  have w := Manifest.member (R:=a.mapOut) e
  exact ⟨w.1.1,w.1.2,w.2⟩

end Room
end
end Barrier.Lift.Layout

