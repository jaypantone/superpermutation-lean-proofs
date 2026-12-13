import Triad.RunList

/-! The first turn is represented as a trip if and only if its
incoming site exists. Both choices lead to the same final port. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}
variable {u v w : Port α} {l : Fin g} {E Y : Edge α g} {d : Dart (Point α g) g}
  {A : Trace (Point α g) g} {K : List (Trip α g)} {L : List (Edge α g)}

structure Dispatch (F : Fleet α β) (R : Relays β g) (o : α) (L : List (Edge α g)) (E : Edge α g)
    (u : Port α) (K : List (Trip α g)) (v : Port α) : Prop where
  all : ∀ T∈K, Granted F R o T E.track E.mask
  srcs : (K.map Trip.point).Sublist (E.arrows.map Dart.s)
  exits : (K.map Trip.j).Sublist (E.arrows.map Dart.k)
  active : K≠[]
  links : K.IsChain (fun T S => T.j=S.i)
  moves : Travel u K v
  last : Halt F E.track E.arrows E.t v
  covers : ∀ P, E.course.source P → P∈K.map Trip.point ∨ (P=E.s ∧ P∉L.map Edge.t)
  prior : ∀ Y∈L, Y.t=E.s → ∀ w, Halt F Y.track Y.arrows Y.t w → w=u

theorem RunList.nonempty (r : RunList F R o i M A Q k u K v) : K≠[] := by
  obtain ⟨_,_,rfl,_⟩ := r.start
  simp

namespace Roster
variable (h : Roster F R a o B L)
include h

theorem receive (e : E∈L) (y : Y∈L) (z : Y.t=E.s)
    (m : Halt F Y.track Y.arrows Y.t u) : ∃ k, Reached F B E.track E.mask E.s k u := by
  have f := (h.get y).full.stop
  rw [show Y.course.t=E.course.s from z] at f
  obtain ⟨a,b⟩ := f.unique (h.get e).full.start
  rw [←z,←a,←b]
  obtain ⟨d,t,w,p⟩ := m
  have q := (h.get y).arrive (List.mem_of_getLast? t) (by rw [w];exact p : Land F Y.track d.t d.k u)
  rw [w] at q
  exact ⟨_,q⟩

theorem deliver (e : E∈L) : ∃ u K v, Dispatch F R o L E u K v := by
  have r := h.get e
  have len : 2≤E.arrows.length := r.long h.regular
  by_cases prev : E.s∈L.map Edge.t
  · obtain ⟨Y,y,z⟩ := List.mem_map.mp prev
    obtain ⟨u,m⟩ := (h.get y).last h.regular
    obtain ⟨k,g⟩ := h.receive e y z m
    obtain ⟨K,v,p⟩ := r.sequence h.regular h.nodup r.full.trail (fun _ i => i)
      g (by rintro d;change 2≤E.course.path.length at len;rw [d] at len;contradiction)
    refine ⟨u,K,v,p.all,by rw [p.srcs];exact .refl _,by rw [p.exits];exact .refl _,p.nonempty,p.links,p.moves,p.last,
      fun P src => Or.inl (by rw [p.srcs];exact src),?_⟩
    intro Z w q l s
    obtain rfl := Edge.valid.stop h.regular h.nodup (h.get w) (h.get y) (q.trans z.symm)
    exact s.unique m h.nodup (h.get w).full.stop.toSound
  have v : Full F R a o E.track E.mask E.s E.arrows E.t := r.full
  cases de : E.arrows with
  | nil => rw [de] at len;contradiction
  | cons d A =>
    rw [de] at len v
    obtain ⟨f,p,x⟩ := v.part
    obtain ⟨u,t⟩ := p.land
    have first : d∈E.course.path := by change d∈E.arrows;rw [de];simp
    have sub : ∀ j∈A, j∈E.course.path := by
      intro j m;change j∈E.arrows;rw [de];exact List.mem_cons_of_mem _ m
    obtain ⟨K,z,q⟩ := r.sequence h.regular h.nodup x.trail sub (r.arrive first t)
      (by rintro rfl;contradiction)
    refine ⟨u,K,z,q.all,?_,?_,q.nonempty,q.links,q.moves,?_,?_,?_⟩
    · rw [de,q.srcs,List.map_cons];exact List.sublist_cons_of_sublist _ (.refl _)
    · rw [de,q.exits,List.map_cons];exact List.sublist_cons_of_sublist _ (.refl _)
    · rw [de];exact q.last.prepend _
    · intro P src
      change P∈E.arrows.map Dart.s at src
      rw [de,List.map_cons,List.mem_cons,f] at src
      rcases src with rfl|m
      · exact Or.inr ⟨rfl,prev⟩
      exact Or.inl (by rw [q.srcs];exact m)
    intro Y l j
    exact (prev (List.mem_map.mpr ⟨_,l,j⟩)).elim

end Roster
end
end Barrier.Lift

