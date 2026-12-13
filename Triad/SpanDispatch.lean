import Triad.Dispatch

/-! The delivered trips are a batch of distinct sources.
Their exit sites have the order of the corresponding sweep. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}
variable {u v w : Port α} {l : Fin g} {E Y : Edge α g} {d : Dart (Point α g) g}
  {A : Trace (Point α g) g} {K : List (Trip α g)} {L : List (Edge α g)}

namespace Dispatch
variable (p : Dispatch F R o L E u K v)
include p

theorem entry {T : Trip α g} (y : T∈K) : E.course.source T.point :=
  p.srcs.subset (List.mem_map_of_mem y)

theorem full (h : Roster F R a o B L) (e : E∈L) {T : Trip α g} (y : T∈K) : T.body.Perm a :=
  ((h.get e).live (p.entry y)).perm

theorem ordered (h : Roster F R a o B L) (e : E∈L) :
    K.Pairwise (fun T S => T.j<S.j) := by
  have z : (E.arrows.map Dart.k).Pairwise (· < ·) :=
    List.pairwise_map.mpr ((h.get e).order h.regular)
  have q := z.sublist p.exits
  rw [List.pairwise_map] at q
  exact q

theorem batch (h : Roster F R a o B L) (e : E∈L) : Batch F R o E.track E.mask K := by
  have z {T : Trip α g} (y : T∈K) : F.load E.track E.s.W=F.load E.track T.W := by
    obtain ⟨_,t,b⟩ := List.mem_map.mp (p.entry y)
    have r := (h.get e).full.constant t
    rw [b] at r
    exact r
  exact ⟨p.all,fun _ t _ w => (z t).symm.trans (z w),p.ordered h e,p.links⟩

end Dispatch

structure Delivery (F : Fleet α β) (R : Relays β g) (o : α) (L : List (Edge α g)) where
  start : Edge α g → Port α
  jobs : Edge α g → List (Trip α g)
  stop : Edge α g → Port α
  spec : ∀ E∈L, Dispatch F R o L E (start E) (jobs E) (stop E)

theorem Roster.assign (h : Roster F R a o B L) : Nonempty (Delivery F R o L) := by
  have r : ∀ E : Edge α g, ∃ u K v, E∈L → Dispatch F R o L E u K v := by
    intro E
    by_cases e : E∈L
    · obtain ⟨u,K,v,p⟩ := h.deliver e
      exact ⟨_,_,_,fun _ => p⟩
    exact ⟨([],0),[],([],0),fun p => (e p).elim⟩
  choose f k m w using r
  exact ⟨f,k,m,w⟩

namespace Delivery
variable (p : Delivery F R o L)

theorem unique (h : Roster F R a o B L) : (L.flatMap p.jobs).Nodup := by
  apply List.Nodup.of_map Trip.point
  have aux (S : List (Edge α g)) (w : ∀ E∈S, E∈L) :
      ((S.flatMap p.jobs).map Trip.point).Sublist ((S.flatMap Edge.arrows).map Dart.s) := by
    induction S with
    | nil => exact .refl _
    | cons E S ih =>
      obtain ⟨e,r⟩ := List.forall_mem_cons.mp w
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append]
      exact (p.spec _ e).srcs.append (ih r)
  exact (aux L (fun _ e => e)).nodup h.separate

theorem match_ports (x : E∈L) (y : Y∈L) (e : Y.t=E.s) : p.stop Y=p.start E :=
  (p.spec _ x).prior _ y e _ (p.spec _ y).last

end Delivery
end
end Barrier.Lift

