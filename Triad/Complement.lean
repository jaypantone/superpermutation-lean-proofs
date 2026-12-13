import Triad.Closure
import Mathlib.Data.List.Permutation

/-! List one full row per complementary circular order by starting
with the list of all permutations rooted at the first symbol. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound Nat
variable {α : Type} {a : List α} {s : α} {R : Rows α}

theorem all_bases (g : lawful a s) :
    ∃ U, BasedOn a s U ∧ BlockComplete a U ∧ U.length=(a.length-1).factorial := by
  cases a with
  | nil => have := g.1;contradiction
  | cons x b =>
    let f := fun v : List α => Row.mk (x::v) s (x::v).length
    refine ⟨b.permutations.map f,?_,?_,by simp [List.length_permutations]⟩
    · intro r e
      obtain ⟨t,w,rfl⟩ := List.mem_map.mp e
      have p := (List.mem_permutations.mp w).cons x
      have := p.length_eq
      have := g.1
      exact ⟨⟨p.nodup_iff.mpr g.2.1,mt p.mem_iff.mp g.2.2,by dsimp [f];omega,
        le_rfl⟩,p,rfl,Or.inl rfl⟩
    intro u p
    obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp (p.mem_iff.mpr List.mem_cons_self)
    have c : CyclicEq (v++x::w) (x::(w++v)) :=
      rotated_cyclic (List.isRotated_append (l:=v) (l':=x::w)) (by simp)
    exact ⟨_,List.mem_map.mpr ⟨w++v,List.mem_permutations.mpr
      ((c.perm.symm.trans p).cons_inv),rfl⟩,c.symm⟩

theorem complement (g : lawful a s) (ok : BasedOn a s R) (d : DistinctBlocks R) :
    ∃ D, BasedOn a s D ∧ (a.length-1).factorial=R.length+D.length ∧
      BlockComplete a (R++D) := by
  obtain ⟨U,q,h,l⟩ := all_bases g
  have ref : Refines R U := fun r t => h _ (ok _ t).2.1
  obtain ⟨D,v,e,m⟩ := ref.reserve d
  exact ⟨D,fun _ y => q _ (v _ y),l.symm.trans e,fun u p => Rep.append.mpr (m u (h _ p))⟩

end Barrier.Assemble

