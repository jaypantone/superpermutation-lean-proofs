import Triad.SpanDispatch

/-! The port assigned at an isolated source is the beginning of
its second run. Ports on joint boundaries agree from both sides. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}
variable {u v w : Port α} {l : Fin g} {E Y : Edge α g} {d : Dart (Point α g) g}
  {A : Trace (Point α g) g} {K : List (Trip α g)} {L : List (Edge α g)}

namespace Delivery
variable (p : Delivery F R o L)

def Starts (p : Delivery F R o L) (P : Point α g) (u : Port α) :=
  ∀ E∈L, E.s=P → p.start E=u
def Stops (p : Delivery F R o L) (P : Point α g) (u : Port α) :=
  ∀ E∈L, E.t=P → p.stop E=u

theorem unify (h : Roster F R a o B L) (P : Point α g) :
    ∃ u, p.Starts P u ∧ p.Stops P u := by
  by_cases s : P∈L.map Edge.s
  · obtain ⟨E,e,rfl⟩ := List.mem_map.mp s
    refine ⟨p.start E,fun Y y z => ?_,fun _ x r => p.match_ports e x r⟩
    rw [Edge.valid.start h.regular h.nodup (h.get y) (h.get e) z]
  have a : ∀ u, p.Starts P u := fun _ _ e v => (s (List.mem_map.mpr ⟨_,e,v⟩)).elim
  by_cases t : P∈L.map Edge.t
  · obtain ⟨E,e,rfl⟩ := List.mem_map.mp t
    refine ⟨p.stop E,a _,fun Y y z => ?_⟩
    rw [Edge.valid.stop h.regular h.nodup (h.get y) (h.get e) z]
  exact ⟨([],0),a _,fun _ e v => (t (List.mem_map.mpr ⟨_,e,v⟩)).elim⟩

def network (p : Delivery F R o L) (f : Point α g → Port α) :
    Network (Edge α g) (Point α g) α g :=
  ⟨Edge.s,Edge.t,p.jobs,Edge.track,Edge.mask,f⟩

variable (h : Roster F R a o B L)
include h

theorem graph : ∃ f, Network.Good F R a o (p.network f) L := by
  choose f x y using p.unify h
  refine ⟨f,⟨fun E e => (p.spec E e).batch h e,fun E e _ t => (p.spec E e).full h e t,
    fun E e => (p.spec E e).active,?_,p.unique h,h.starts,h.stops,h.period⟩⟩
  intro E e
  have r := (p.spec E e).moves
  rw [x E.s E e rfl,y E.t E e rfl] at r
  exact r

omit h in
theorem included (f : Point α g → Port α) (e : E∈L) (s : E.course.source P) :
    P∈(p.network f).sites L := by
  rcases (p.spec _ e).covers _ s with r|⟨rfl,u⟩
  · obtain ⟨T,w,rfl⟩ := List.mem_map.mp r
    exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨E,e,w⟩,rfl⟩)))
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem e),
      fun d => u (List.mem_toFinset.mp d)⟩))))

theorem cover (f : Point α g → Port α) : Network.Covers F R a o (p.network f) L := by
  intro P i M k
  obtain ⟨E,e,c⟩ := h.covers k
  rcases c with rfl|s
  · by_cases src : E.t∈L.map Edge.s
    · obtain ⟨Y,y,q⟩ := List.mem_map.mp src
      exact p.included f y (by rw [←show Y.course.s=E.course.t from q]; exact (h.get y).from_start h.regular)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem e),
        fun d => src (List.mem_toFinset.mp d)⟩))))
  exact p.included f e s

end Delivery
end
end Barrier.Lift

