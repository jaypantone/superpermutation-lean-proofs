import Triad.TailTime

/-! On an authentic page with given prediction amounts, the free
file can be converted back to the physical file uniquely. -/
namespace Barrier.Ledger
noncomputable section
set_option synthInstance.maxSize 1024
variable {x y : Store} {i t H : ℕ} {v w : Message} {R : File} {mu : Digit}

theorem overlay_unique {s : ℕ} {r : Record} {A B : File}
    (p : Pending A s r v) (q : Pending B s r v)
    (e : overlay s r A=overlay s r B) : A=B := by
  cases r with
  | none => exact e
  | some n =>
    funext k
    by_cases a : k=index s n
    · rw [a]
      exact add_right_cancel ((p n rfl).trans (q n rfl).symm)
    simpa [overlay,a] using congrFun e k

theorem moved_latest (a : Correct x t v w) :
    Pending (overlay (t+62) x.page.due x.R) (t+63) x.page.recent v := by
  intro n h
  rw [overlay_off _ _ _ (by simp only [index]; omega)]
  exact a.latest _ h

theorem Correct.unique (a : Correct x t v w) (b : Correct y t v w)
    (c : x.page=y.page) (e : x.view t=y.view t) : x=y := by
  have h := moved_latest a
  have j := a.older
  unfold Store.view at e
  rw [c] at e h j
  have f := overlay_unique j b.older (overlay_unique h (moved_latest b) e)
  cases x; cases y; congr

theorem Stage.unique (u : Stage H t R mu i x) (v : Stage H t R mu i y) : x=y :=
  u.physical.unique v.physical (u.page.trans v.page.symm) (u.view.trans v.view.symm)

end
end Barrier.Ledger

