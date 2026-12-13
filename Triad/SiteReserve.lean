import Triad.Manifest

/-! To obtain a coordinate system on all slots, insert dummy
coordinates before and after the band. An empty subblock within
the band uses its first raw position as a placeholder. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096

namespace Manifest
variable {U : Type} {g s t i j k h : ℕ} {x y z : Box} {u v : U}
  {a b : Fin g} {l m : Site s t} {S : Finset (Patch U s t)}
  {n : Patch U s t → ℕ} {f : Flags g} {r q : Patch U s t} {p w : Job}
variable {R : Manifest U g s t}

def defaultSite (R : Manifest U g s t) (f : Flags g) (r : Patch U s t) :=
  if p : ∃ a, R.plot.pick f r a then p.choose.val
  else if q : (R.plot.raw r).Nonempty then ((R.plot.raw r).min' q).val else 0

theorem default_mem (e : (R.plot.raw r).Nonempty) :
    ∃ a∈R.plot.raw r, R.defaultSite f r=a.val := by
  unfold defaultSite
  split
  · next p => exact ⟨_,p.choose_spec.raw,rfl⟩
  exact ⟨_,min'_mem _ e,rfl⟩

def spot (R : Manifest U g s t) (f : Flags g) (z : Box) (u : U) (l : Site s t) :=
  if R.live z u then
    if l.1.level.val<R.m (z.height-1) then index l
    else if l.1.level.val<R.m z.height then R.defaultSite f (z,u,l) else g+index l
  else index l

theorem spot_middle (e : R.live z u) (b : band R.m z l.1.level.val) :
    R.spot f z u l=R.defaultSite f (z,u,l) := by
  rw [spot,ite_eq_left e,ite_eq_right (not_lt.mpr b.1),ite_eq_left b.2]

theorem located (e : R.plot.pick f (z,u,l) a) : R.spot f z u l=a.val := by
  obtain ⟨d,b⟩ := member e.raw
  have p : ∃ i, R.plot.pick f (z,u,l) i := ⟨a,e⟩
  rw [spot_middle d b,defaultSite,dite_eq_left p,e.unique p.choose_spec]

theorem middle (e : R.live z u) (b : band R.m z l.1.level.val) :
    ∃ a∈R.plot.raw (z,u,l), R.spot f z u l=a.val := by
  have h := card_pos.mp ((R.pos _).trans_eq (R.full e b).symm)
  rw [spot_middle e b]
  exact default_mem h

theorem trichotomy (q : R.live z u) (l : Site s t) :
    (l.1.level.val<R.m (z.height-1) ∧ R.spot f z u l=index l) ∨
    (band R.m z l.1.level.val ∧ ∃ a∈R.plot.raw (z,u,l), R.spot f z u l=a.val) ∨
    (R.m z.height≤l.1.level.val ∧ R.spot f z u l=g+index l) := by
  by_cases a : l.1.level.val<R.m (z.height-1)
  · exact .inl ⟨a,by rw [spot,ite_eq_left q,ite_eq_left a]⟩
  by_cases b : l.1.level.val<R.m z.height
  · exact .inr (.inl ⟨⟨not_lt.mp a,b⟩,middle q ⟨not_lt.mp a,b⟩⟩)
  exact .inr (.inr ⟨not_lt.mp b,by rw [spot,ite_eq_left q,ite_eq_right a,ite_eq_right b]⟩)

theorem spot_strict (d : l.1.level≤m.1.level) (i : index l < index m) :
    R.spot f z u l<R.spot f z u m := by
  have p : l.1.level.val≤m.1.level.val := d
  have t := R.mono (Nat.sub_le z.height 1)
  by_cases q : R.live z u
  · rcases trichotomy (f:=f) q l with ⟨a,h⟩|⟨⟨a,b⟩,x,y,r⟩|⟨a,h⟩ <;>
      rcases trichotomy (f:=f) q m with ⟨e,w⟩|⟨⟨e,k⟩,x',y',r'⟩|⟨e,w⟩ <;> try omega
    · rw [h,r'];exact (index_lt _).trans_le (starts y')
    rw [r,r'];exact by_site y y' i
  rw [spot,spot,ite_eq_right q,ite_eq_right q];exact i

def floor (R : Manifest U g s t) (f : Flags g) : Floor U s t where
  toArena := R.arena
  spot := R.spot f
  depth _ _ _ _ h := spot_strict h.le (index_level h)
  index _ _ _ _ _ h := spot_strict le_rfl (index_next h)

end Manifest
end
end Barrier.Lift.Layout

