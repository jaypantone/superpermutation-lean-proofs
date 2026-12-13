import Triad.Passage
import Triad.Allocation16

/-! Translate short and full moves over a symbolic alphabet into rows in
the transport library. The relabeling may identify symbols outside
the support of a walk. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Transport
variable {α β : Type} {u v w : List β} {q : ℕ} {t : List (Passage.Row β)}

theorem rot_rotate (u : List β) (j : ℕ) : rot u j=u.rotate j := by
  rw [rot_eq_drop_append_take,List.rotate_eq_drop_append_take_mod]

theorem cyclic_rotated (e : CyclicEq u v) : List.IsRotated u v := by
  obtain ⟨j,h⟩ := e
  exact ⟨j.val, (rot_rotate u _).symm.trans h⟩

theorem rotated_cyclic (e : List.IsRotated u v) (p : u≠[]) : CyclicEq u v := by
  obtain ⟨j,rfl⟩ := e
  rw [← rot_rotate]
  exact CyclicEq.of_rot p j

def letterRow (f : β→α) (s : α) (r : Passage.Row β) : Row α :=
  ⟨r.1.map f,s,r.1.length-r.2⟩

variable (f : β→α) (s : α)

theorem step_row (h : Passage.Step u q v) (r : ℕ) :
    (letterRow f s (u,q)).Compatible (letterRow f s (v,r)) := by
  have g : Passage.Step (u.map f) q (v.map f) := by
    cases h with
    | slide x B z => simpa using Passage.Step.slide (f x) (B.map f) (f z)
    | turn B x y z => simpa using Passage.Step.turn (B.map f) (f x) (f y) (f z)
  have p := Passage.compatible g
  unfold Passage.tail Passage.head at p
  rw [List.length_rotate, List.length_map,← rot_rotate] at p
  simp only [Row.Compatible,Row.tail,Row.head,letterRow,List.length_map]
  simpa only [List.length_map] using p

theorem trail_from (g : Passage.Walk u t v) (last : Row α)
    (e : last.head=Passage.head (v.map f)) (r : Row α) (m : r.tail=Passage.head (u.map f)) :
    RowTrailCompatible r (t.map (letterRow f s) ++ [last]) := by
  induction g generalizing r with
  | stop => exact ⟨m.trans e.symm,True.intro⟩
  | @push a b c d _ h _ ih =>
    exact ⟨m,ih e _ (step_row f s h 0)⟩

theorem trail_closed (h : Passage.Walk u t u) (p : t≠[]) :
    ClosedTrail (t.map (letterRow f s)) := by
  cases h with
  | stop => contradiction
  | @push a b c d _ g tail =>
    exact closedTrail_of_pathRunsTo
      (trail_from f s tail (letterRow f s (_,d)) rfl _ (step_row f s g 0))

theorem walk_tax (h : ∀ r∈t, r.2≤r.1.length) :
    tax (t.map (letterRow f s))=(t.map Prod.snd).sum := by
  rw [tax,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r e
  simp only [Function.comp_apply,Row.charge,letterRow,List.length_map]
  have := h r e
  omega

end Barrier.Assemble

