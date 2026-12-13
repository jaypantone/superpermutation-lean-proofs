import Triad.Recolor
import Triad.Fibers

namespace Triad.Board
noncomputable section
open Classical Finset
variable {s t : ℕ} {α : Type*} {B : Board α s t}

/-- Partial matching conditioned on arbitrary auxiliary data. The conditioning
must be invariant under recoloring the path. Both directions have this same
exceptional set, even when the actual mobile digits are random. -/
theorem relative (O : Owners B) (S : Finset (α → Tag s)) (K : ℕ)
    (size : ∀ c, (missed t c).card * 3^K < 3^t)
    (closed : ∀ f ∈ S, ∀ p, O.paint f p ∈ S) :
    (S.filter (fun f => ¬ ∃ a, B.emits f a)).card * (3^s)^K ≤ S.card := by
  have h := redistribution S (fun f => B.path f) (fun f => dead (f B.mobile) t)
    O.paint ((3^s)^K) closed (fun _ _ _ => O.painted _ _)
    (fun _ _ _ => by rw [O.mobile_fixed]) (fun _ _ _ => O.paint_back _ _)
    (fun _ _ => dead_bound _ _ size)
  simpa only [blocked] using h

theorem same_exception {tag : α → Tag s} :
    (¬ ∃ a, B.emits tag a) ↔ ¬ ∃ a, B.receives tag a := by
  rw [← blocked,← blocked_reverse]

/-- Partition by the board selected by qualification and by its owner map.
In use, discarded strata can first be removed from S. -/
theorem by_class {Y : Type*} (S : Finset (α → Tag s)) (kind : (α → Tag s) → Y)
    (board : Y → Board α s t) (K : ℕ)
    (size : ∀ c, (missed t c).card * 3^K < 3^t)
    (closed : ∀ y ∈ S.image kind, ∃ O : (board y).Owners,
      ∀ f ∈ S, kind f = y → ∀ p, O.paint f p ∈ S ∧ kind (O.paint f p) = y) :
    (S.filter fun f => ¬ ∃ a, (board (kind f)).emits f a).card * (3^s)^K ≤ S.card := by
  refine combine_fibers S kind (fun f => ¬ ∃ a, (board (kind f)).emits f a) ((3^s)^K) ?_
  intro y hy
  obtain ⟨O,e⟩ := closed y hy
  let U := S.filter fun f => kind f = y
  have u : (U.filter (fun f => ¬ ∃ a, (board (kind f)).emits f a)) =
      (U.filter (fun f => ¬ ∃ a, (board y).emits f a)) := by
    refine filter_congr fun f hf => ?_
    rw [(mem_filter.mp hf).2]
  rw [u]
  apply relative O U K size
  intro f hf p
  obtain ⟨a,b⟩ := mem_filter.mp hf
  exact mem_filter.mpr (e f a b p)
end
end Triad.Board
