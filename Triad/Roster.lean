import Triad.Edges

/-! All retained full sweeps form a finite set, even if the ambient
type of letters is infinite. Use the permutation at the initial cut
as a key. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}

theorem Point.Sound.unique (p : P.Sound F a o i) (q : Q.Sound F a o j)
    (eq : P.body=Q.body) : P=Q := by
  obtain ⟨e,h⟩ := List.cons.inj eq
  obtain ⟨r,t⟩ := p.clean.unique q.clean h
  cases P;cases Q;congr

structure Roster (F : Fleet α β) (R : Relays β g) (a : List α) (o : α)
    (B : Catalogue β g) (L : List (Edge α g)) : Prop where
  regular : B.Regular R a.length
  nodup : a.Nodup
  mem : ∀ E, E∈L ↔ E.valid F R a o B
  once : L.Nodup

namespace Roster
variable {L : List (Edge α g)} {E Y : Edge α g}

theorem make (b : B.Regular R a.length) (n : a.Nodup) (F : Fleet α β) (o : α) :
    ∃ L, Roster F R a o B L := by
  let S := {E : Edge α g | E.valid F R a o B}
  have r : S.Finite := by
    refine Set.Finite.of_injOn (f:=fun E : Edge α g => E.s.body)
      (t:=(a.permutations.toFinset : Set (List α))) ?_ ?_ a.permutations.toFinset.finite_toSet
    · intro E h
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr
        (show E.valid F R a o B from h).full.start.perm)
    intro E he Y hy e
    change E.valid F R a o B at he
    change Y.valid F R a o B at hy
    exact he.start b n hy (he.full.start.toSound.unique hy.full.start.toSound e)
  exact ⟨r.toFinset.toList,b,n,fun _ => Finset.mem_toList.trans r.mem_toFinset,
    Finset.nodup_toList _⟩

variable (h : Roster F R a o B L)
include h

theorem get (e : E∈L) : Kept F R a o B E.track E.mask E.course := (h.mem _).mp e

theorem starts : (L.map Edge.s).Nodup :=
  h.once.map_on fun _ e _ w => Edge.valid.start h.regular h.nodup (h.get e) (h.get w)

theorem stops : (L.map Edge.t).Nodup :=
  h.once.map_on fun _ e _ w => Edge.valid.stop h.regular h.nodup (h.get e) (h.get w)

theorem separate : ((L.flatMap Edge.arrows).map Dart.s).Nodup := by
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨fun _ e => (h.get e).simple h.regular,h.once.pairwise_of_forall_ne ?_⟩
  intro E e Y y ne P p q
  exact ne (Edge.valid.same h.regular h.nodup (h.get e) (h.get y) p q)

theorem covers (p : P.Admitted F R a o i M) : ∃ E∈L, E.course.cut P := by
  obtain ⟨J,k,v⟩ := h.regular.find h.nodup p
  exact ⟨⟨i,M,J⟩,(h.mem _).mpr k,v⟩

theorem continuation (p : P.Live F R a o i M)
    {C : Course (Local (β i) g) g} (r : B.allowed i M C) (eq : P.scan F i=C.s) :
    P∈L.map Edge.s := by
  obtain ⟨J,k,_,u⟩ := h.regular.beginning p r eq
  exact List.mem_map.mpr ⟨⟨i,M,J⟩,(h.mem _).mpr k,u⟩

end Roster
end
end Barrier.Lift

