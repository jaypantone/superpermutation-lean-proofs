import Triad.Routes
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.SDiff

/-! Count open paths by terminal vertices without continuation. In a
partial injection the number of missing starts is the same. -/
namespace Barrier.Paths
noncomputable section
open scoped Classical
variable {E X : Type} {s t : E → X} {u v w : X} {L : List E} {e : E}

theorem Follows.back (p : Follows s t u L v) (n : (L.map t).Nodup)
    (h : e∈L) (f : s e=v) : u=v := by
  induction p with
  | stay => rfl
  | @step a L v r ih =>
    rcases List.mem_cons.mp h with rfl|w
    · exact f
    obtain ⟨ne,d⟩ := List.nodup_cons.mp n
    have k := ih d w f
    obtain ⟨y,b,m⟩ := r.last (List.ne_nil_of_mem w)
    exact (ne (List.mem_map.mpr ⟨y,b,m.trans k.symm⟩)).elim

def excess (s t : E → X) (L : List E) := ((L.map t).toFinset \ (L.map s).toFinset).card

theorem reverse_excess (p : (L.map s).Nodup) (q : (L.map t).Nodup) :
    excess s t L=excess t s L := by
  unfold excess
  rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm,
    List.toFinset_card_of_nodup p,List.toFinset_card_of_nodup q,List.length_map,List.length_map]

namespace Part
variable {M : List (Part E X)} {P Q : Part E X}
def loose (P : Part E X) := decide (P.a≠P.b)
def openCount (M : List (Part E X)) := (M.map fun P => P.loose.toNat).sum

theorem apart_cases (d : M.Pairwise apart) (a : P∈M) (b : Q∈M) : P=Q ∨ P.apart Q := by
  induction M with
  | nil => contradiction
  | cons p M ih =>
    obtain ⟨e,f⟩ := List.pairwise_cons.mp d
    rcases List.mem_cons.mp a with rfl|v <;> rcases List.mem_cons.mp b with rfl|z
    · exact Or.inl rfl
    · exact Or.inr (e _ z)
    · exact Or.inr (e _ v).symm
    exact ih f v z

theorem exclusive {f : Part E X → List X} (d : (M.flatMap f).Nodup)
    (a : P∈M) (b : Q∈M) (ne : P≠Q) : List.Disjoint (f P) (f Q) := by
  induction M with
  | nil => contradiction
  | cons r M ih =>
    rw [List.flatMap_cons,List.nodup_append] at d
    rcases List.mem_cons.mp a with rfl|v <;> rcases List.mem_cons.mp b with rfl|z
    · contradiction
    · exact fun _ k t => d.2.2 _ k _ (List.mem_flatMap.mpr ⟨_,z,t⟩) rfl
    · exact fun _ k t => d.2.2 _ t _ (List.mem_flatMap.mpr ⟨_,v,k⟩) rfl
    exact ih d.2.1 v z

theorem terminal (h : ∀ p∈M, p.ok s t) (d : M.Pairwise apart)
    (p : (M.flatMap edges).Perm L) (n : (L.map t).Nodup)
    (a : P∈M) (z : P.a≠P.b) : P.b∉L.map s := by
  intro mem
  obtain ⟨e,q,w⟩ := List.mem_map.mp mem
  obtain ⟨Q,m,u⟩ := List.mem_flatMap.mp (p.mem_iff.mpr q)
  have nd : (Q.edges.map t).Nodup := by
    have k := (p.map t).nodup_iff.mpr n
    rw [List.map_flatMap,List.flatMap_def,List.nodup_flatten] at k
    exact k.1 _ (List.mem_map_of_mem m)
  by_cases eq : P=Q
  · subst Q; exact z ((h _ a).2.back nd u w)
  have y := (apart_cases d a m).resolve_left eq
  have ex : ∃ f∈Q.edges, t f=P.b := by
    have aux {l : List E} {x y : X} (g : Follows s t x l y) (k : e∈l) :
        s e=x ∨ ∃ f∈l, t f=s e := by
      induction g with
      | stay => contradiction
      | step f _ ih =>
        rcases List.mem_cons.mp k with rfl|v
        · exact Or.inl rfl
        rcases ih v with u|⟨j,r,l⟩
        · exact .inr ⟨_,List.mem_cons_self,u.symm⟩
        exact .inr ⟨_,List.mem_cons_of_mem _ r,l⟩
    rw [← w]
    exact (aux (h _ m).2 u).resolve_left (fun eq => y.1 (w.symm.trans eq))
  obtain ⟨f,r,k⟩ := ex
  obtain ⟨j,b,v⟩ := (h P a).2.last (h P a).1
  have d' := (p.map t).nodup_iff.mpr n
  rw [List.map_flatMap] at d'
  exact exclusive d' a m eq (List.mem_map.mpr ⟨j,b,v⟩) (List.mem_map.mpr ⟨f,r,k⟩)

end Part
end
end Barrier.Paths

