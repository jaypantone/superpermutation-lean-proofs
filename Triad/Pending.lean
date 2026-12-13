import Triad.Allocation16
import Triad.FinishWord

/-! Actual circular coverage at the transition through sixteen letters
and at the handoff to pending charts. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Partition
variable {α : Type} [DecidableEq α] {q A : ℕ} {a xs ys : List α} {s y : α}
  {rs vs us ds : Rows α}

theorem Space.complete (h : Space a xs s q A ds vs us)
    (p : Fresh a s xs) (b : BasedOn a s rs) (d : BasedOn a s ds)
    (e : BlockComplete a (rs++ds)) :
    BlockComplete (xs++a) (grow xs rs++vs++us) := by
  have g := p.complete (base_add b d) e
  rw [grow_sum] at g
  intro x m
  rcases Rep.append.mp (g x m) with v|w
  · exact Rep.append.mpr (Or.inl (Rep.append.mpr (Or.inl v)))
  exact Rep.append.mpr ((h.cover _ w).imp_left (fun i => Rep.append.mpr (Or.inr i)))

omit [DecidableEq α] in
theorem shift (d : BasedOn a s ds) (x : List α) (y : α)
    (p : Rep (Transport.packingRows ds y) x) : Rep (chartRows (ds.map Row.base) y s) x := by
  obtain ⟨r,m,h⟩ := p
  obtain ⟨t,e,g⟩ := List.mem_flatMap.mp m
  have q := (Transport.rows_cyclicEq_iff_inInsertionBlock (d _ e).1 y x).mp ⟨_,g,h⟩
  obtain ⟨u,z,k⟩ := (fullChart_cyclicEq_iff_inInsertionBlock _ _ _ s).mpr q
  exact ⟨u,List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem e,z⟩,k⟩

theorem chart_complete (p : Fresh a s (y::ys)) (b : BasedOn a s rs)
    (d : BasedOn a s ds) (e : BlockComplete a (rs++ds)) :
    BlockComplete (y::(ys++a)) (grow (y::ys) rs++chartRows ((grow ys ds).map Row.base) y s) := by
  have g := p.complete (base_add b d) e
  rw [grow_sum] at g
  intro x m
  apply Rep.append.mpr
  exact (Rep.append.mp (g x m)).imp_right (shift (p.rest.base d) _ y)

theorem Space.final (h : Space a xs s q A ds vs us) (p : Fresh a s ((y::ys)++xs))
    (b : BasedOn a s rs) (d : BasedOn a s ds) (e : BlockComplete a (rs++ds)) :
    BlockComplete (y::(ys++(xs++a)))
      (grow ((y::ys)++xs) rs++grow (y::ys) vs++chartRows ((grow ys us).map Row.base) y s) := by
  have g := chart_complete p.after' (base_add (p.before'.base b) h.rows)
    h.hold (h.complete p.before' b d e)
  rw [grow_sum,← grow_cat] at g
  exact g

end Barrier.Assemble

