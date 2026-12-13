import Triad.Dress

/-! The wheel construction realizes an actual family above every
permutation of the old alphabet, independently of its cut. -/
namespace Barrier.Lap
open Hooks Assemble SuperpermutationUpperBound
variable {α : Type} [DecidableEq α] {a xs d : List α} {s : α} {k m : ℕ}
  {o : U → U} {S : List (Checkpoint d.length o)} {ws : List (List (Move α))}

theorem supply (h : Fresh a s xs) (e : d.Perm a) (b : Base d)
    (m : d.length=2*k) (l : Labeling a xs) (g : Wheels d o k S ws) :
    Above a xs s k (S.length*(k*(2*k+77))) d := by
  let row := letterRow l.f s
  have size (r : Move α) (z : Represents d r) : 3≤r.1.length := by
    have u := (l.perm e z).length_eq
    rw [List.length_map] at u
    rw [u]; exact h.size
  have whole : ∀ r∈ws.flatten, Represents d r ∧ (r.2=0 ∨ r.2=2) := by
    intro r t
    obtain ⟨w,u,v⟩ := List.mem_flatten.mp t
    exact g.shows u _ v
  have trails : ∀ v∈ws.map (List.map row), ClosedTrail v ∧ v.length=k*(2*k+77) ∧ tax v=60*k := by
    intro v hy
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,_,q⟩ := g.origin _ t
    obtain ⟨_,path⟩ := q.closed
    refine ⟨trail_closed _ _ path ?_,by rw [List.length_map,q.count,m],?_⟩
    · apply List.length_pos_iff.mp
      rw [q.count]
      have := b.long
      exact Nat.mul_pos (by omega) (by omega)
    refine (walk_tax l.f s ?_).trans q.tax
    intro r y
    obtain ⟨z,c⟩ := g.shows t _ y
    have := size r z
    omega
  refine ⟨ws.flatten.map row,?_,⟨_,List.map_flatten.symm,trails⟩,?_,?_,?_⟩
  · intro r t
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp t
    obtain ⟨z,c⟩ := whole _ v
    have p := l.perm e z
    have := size u z
    refine ⟨⟨p.nodup_iff.mpr h.plain,fun y => h.apart (p.mem_iff.mp y),?_,?_⟩,p,rfl,?_⟩
    all_goals simp only [row,letterRow,List.length_map]; omega
  · rw [DistinctBlocks,List.pairwise_map]
    apply g.once.imp_of_mem
    intro x y i j ne rot
    apply ne
    have t : List.IsRotated ((x.1.map l.f).map l.g) ((y.1.map l.f).map l.g) :=
      (cyclic_rotated rot).map l.g
    rwa [l.back e (whole _ i).1,l.back e (whole _ j).1] at t
  · rw [List.map_flatten,(hook_sums trails).1,List.length_map,g.count]
  intro v y
  obtain ⟨u,w,rfl⟩ := List.mem_map.mp y
  exact l.above e (List.length_pos_iff.mp b.long) (whole _ w).1

theorem produce (h : Fresh a s xs) (size : xs.length=16) (mod : a.length%4=0)
    (m : a.length=2*k) (S : List (Checkpoint a.length o)) (distinct : S.Nodup)
    (e : d.Perm a) : Above a xs s k (S.length*(k*(2*k+77))) d := by
  obtain ⟨l⟩ := labeling h size
  have b : Base d :=
    ⟨e.nodup_iff.mpr h.plain.of_append_right,by rw [e.length_eq];have := h.enough;omega,
      by rw [e.length_eq,mod]⟩
  have M := e.length_eq.trans m
  suffices ∃ T : List (Checkpoint d.length o), T.Nodup ∧ T.length=S.length by
    obtain ⟨T,t,u⟩ := this
    obtain ⟨ws,w⟩ := wheels b M T t
    rw [← u]
    exact supply h e b M l w
  rw [e.length_eq]
  exact ⟨S,distinct,rfl⟩

end Barrier.Lap

