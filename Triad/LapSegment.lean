import Triad.GatePath

namespace Barrier.Lap
open Passage
variable {α : Type}

abbrev Move (α : Type) := Passage.Row (Letter α)
def separate (r t : Move α) := ¬List.IsRotated r.1 t.1
def Represents (a : List α) (r : Move α) :=
  ∃ q p, On a p q ∧ List.IsRotated (emit q) r.1

namespace Mark
variable {M N : Mark α} {a : List α} {r t : Move α}

def Appears (M : Mark α) (r : Move α) :=
  (∃ j, M.Interior j ∧ r=(emit (M.regular j),0)) ∨
  (∃ i, List.IsRotated (emit (M.hook i)) r.1 ∧ (r.2=0 ∨ r.2=2))

theorem Appears.rep (h : Good a M) (e : M.Appears r) :
    Represents a r ∧ (r.2=0 ∨ r.2=2) := by
  rcases e with ⟨j,m,rfl⟩|⟨i,g,v⟩
  · exact ⟨⟨_,_,regular_on h m,List.IsRotated.refl _⟩,Or.inl rfl⟩
  exact ⟨⟨_,_,onHook h i,g⟩,v⟩

theorem Appears.key (b : Base a) (h : Good a M) (g : Good a N)
    (e : M.Appears r) (f : N.Appears t) (q : List.IsRotated r.1 t.1) : M.id=N.id := by
  rcases e with ⟨j,m,rfl⟩|⟨i,d,_⟩ <;> rcases f with ⟨k,l,rfl⟩|⟨o,v,_⟩
  · exact (regular_unique b h g m l q).1
  · exact (Mark.separate h g m (q.trans v.symm)).elim
  · exact (Mark.separate g h l (q.symm.trans d.symm)).elim
  exact (hook_unique b h g ((d.trans q).trans v.symm)).1

structure Segment (M N : Mark α) (u : List (Move α)) : Prop where
  walk : Walk M.start u N.start
  count : u.length=M.A.length+7
  toll : (u.map Prod.snd).sum=4
  reps : ∀ r∈u, M.Appears r
  distinct : u.Pairwise Lap.separate

theorem indexes {j : ℕ} (e : j∈List.range' 2 (M.A.length-3)) : M.Interior j := by
  rw [List.mem_range'_1] at e
  exact ⟨e.1,by omega⟩

theorem each_pair {β : Type*} {u : List β} {R : β → β → Prop}
    (h : u.Nodup) (e : ∀ i∈u, ∀ j∈u, i ≠ j → R i j) : u.Pairwise R := by
  induction u with
  | nil => exact .nil
  | cons a u ih =>
    obtain ⟨ne,z⟩ := List.nodup_cons.mp h
    exact .cons (fun b g => e a List.mem_cons_self b (List.mem_cons_of_mem _ g)
        (fun s => ne (s.symm ▸ g)))
      (ih z (fun i x j y => e _ (List.mem_cons_of_mem _ x) _ (List.mem_cons_of_mem _ y)))

theorem path (b : Base a) (h : Good a M) (g : Good a N)
    (e : N.id=M.id.next M.A.length) :
    ∃ u, Segment M N u := by
  obtain ⟨rows,d⟩ := gate h g e
  have toll (i : Time) : (rows i).2=0 ∨ (rows i).2=2 := by
    have k (u v : List (Letter α)) (p : List (Move α)) (w : Walk u p v) :
        ∀ r∈p, r.2=0 ∨ r.2=2 := by
      induction w with
      | stop => simp
      | push f _ ih =>
        intro r m
        rcases List.mem_cons.mp m with rfl|m
        · cases f <;> simp
        exact ih _ m
    exact k _ _ _ d.legal _ (List.mem_map_of_mem (List.mem_finRange i))
  refine ⟨_,(portion h).append d.legal,?_,?_,?_,?_⟩
  · have := h.first
    simp [slideRows];omega
  · rw [List.map_append,List.sum_append,free,d.bill]
  · intro r membership
    rcases List.mem_append.mp membership with u|u
    · obtain ⟨j,m,rfl⟩ := List.mem_map.mp u
      exact Or.inl ⟨_,indexes m,rfl⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    exact Or.inr ⟨i,d.shown i,toll i⟩
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · rw [slideRows,List.pairwise_map]
    apply each_pair (List.nodup_range' _ (by decide))
    intro j m k l ne q
    exact ne (regular_unique b h h (indexes m) (indexes l) q).2
  · rw [List.pairwise_map]
    apply (List.nodup_finRange 10).imp
    intro i j ne q
    exact ne (hook_unique b h h (((d.shown i).trans q).trans (d.shown j).symm)).2
  intro r u t v q
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp u
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp v
  exact Mark.separate h h (indexes m) (q.trans (d.shown i).symm)

end Mark
end Barrier.Lap

