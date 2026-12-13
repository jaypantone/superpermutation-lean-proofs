import Triad.Grow

/-! Deleting distinct representatives from a possibly redundant
inventory. Every represented class survives in the two lists together. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} {a x : List α} {s : α} {rs us vs ds : Rows α} {r : Row α}

def Rep (rs : Rows α) (x : List α) := ∃ r∈rs, CyclicEq r.base x
def Refines (rs us : Rows α) := ∀ r∈rs, Rep us r.base

theorem Rep.append : Rep (rs++us) x ↔ Rep rs x ∨ Rep us x := by
  constructor
  · rintro ⟨t,h,e⟩
    rcases List.mem_append.mp h with h|h
    · exact Or.inl ⟨_,h,e⟩
    exact Or.inr ⟨_,h,e⟩
  rintro (⟨t,h,e⟩|⟨t,h,e⟩)
  · exact ⟨_,List.mem_append_left _ h,e⟩
  exact ⟨_,List.mem_append_right _ h,e⟩

theorem Rep.cons : Rep (r::rs) x ↔ CyclicEq r.base x ∨ Rep rs x := by
  simp only [Rep,List.mem_cons]
  constructor
  · rintro ⟨t,h,e⟩
    rcases h with rfl|m
    · exact Or.inl e
    exact Or.inr ⟨_,m,e⟩
  rintro (e|⟨t,h,e⟩)
  · exact ⟨_,Or.inl rfl,e⟩
  exact ⟨_,Or.inr h,e⟩

theorem Rep.via (p : Rep rs x) (q : Refines rs us) : Rep us x := by
  obtain ⟨r,m,c⟩ := p
  obtain ⟨t,d,e⟩ := q r m
  exact ⟨_,d,e.trans c⟩

theorem Refines.reserve (d : DistinctBlocks rs) (p : Refines rs us) :
    ∃ ds, (∀ r∈ds, r∈us) ∧ us.length=rs.length+ds.length ∧
      ∀ x, Rep us x → Rep rs x ∨ Rep ds x := by
  induction rs generalizing us with
  | nil => exact ⟨us,fun _ m => m,by simp,fun _ q => Or.inr q⟩
  | cons r rs ih =>
    obtain ⟨ne,g⟩ := List.pairwise_cons.mp d
    obtain ⟨j,m,h⟩ := p r List.mem_cons_self
    obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    have left : Refines rs (a++b) := by
      intro t e
      obtain ⟨u,i,k⟩ := p _ (List.mem_cons_of_mem _ e)
      refine ⟨u,?_,k⟩
      rw [List.mem_append,List.mem_cons] at i
      rcases i with w|w|w
      · exact List.mem_append_left _ w
      · subst u
        exact (ne _ e (h.symm.trans k)).elim
      exact List.mem_append_right _ w
    obtain ⟨ds,z,l,take⟩ := ih g left
    refine ⟨ds,?_,?_,?_⟩
    · intro y w
      rcases List.mem_append.mp (z _ w) with m|m
      · exact List.mem_append_left _ m
      exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
    · simp only [List.length_append,List.length_cons] at l ⊢
      omega
    intro x e
    rw [Rep.append,Rep.cons] at e
    rw [Rep.cons]
    rcases e with q|q|q
    · exact (take x (Rep.append.mpr (Or.inl q))).imp_left Or.inr
    · exact Or.inl (Or.inl (h.symm.trans q))
    exact (take x (Rep.append.mpr (Or.inr q))).imp_left Or.inr

theorem peel (q : BlockComplete a (us++vs)) (p : Refines rs vs) (d : DistinctBlocks rs)
    (b : BasedOn a s vs) :
    ∃ ds, BasedOn a s ds ∧ vs.length=rs.length+ds.length ∧ BlockComplete a (us++rs++ds) := by
  obtain ⟨ds,h,l,f⟩ := p.reserve d
  refine ⟨ds,fun _ m => b _ (h _ m),l,?_⟩
  intro x e
  apply Rep.append.mpr
  rcases Rep.append.mp (q _ e) with a|v
  · exact Or.inl (Rep.append.mpr (Or.inl a))
  exact (f x v).imp_left (fun u => Rep.append.mpr (Or.inr u))

end Barrier.Assemble

