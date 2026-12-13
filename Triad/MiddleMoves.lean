import Triad.Ordinary
import Triad.Passage

namespace Barrier.Lap.Mark
open Passage
variable {α : Type} {a : List α}

def slideRows (M : Mark α) (j k : ℕ) :=
  (List.range' j k).map (fun n => (emit (M.regular n),0))

theorem oneSlide (M : Mark α) {j : ℕ} (e : j<M.A.length) :
    Step (emit (M.regular j)) 0 (emit (M.regular (j+1))) := by
  have drop : M.A.drop j=M.A[j]::M.A.drop (j+1) := List.drop_eq_getElem_cons e
  have take : M.A.take (j+1)=M.A.take j++[M.A[j]] := by
    rw [List.take_add_one,List.getElem?_eq_getElem e];rfl
  rw [regular_emit,regular_emit,drop,take]
  simpa only [old,List.map_cons,List.map_append,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] using Step.slide (.inl M.A[j]) (old (M.A.drop (j+1))++tag M.y::
    (old M.B++tag M.z::(emit M.rest++old (M.A.take j)))) (tag M.x)

theorem slideWalk (M : Mark α) (j k : ℕ) (h : j+k≤M.A.length) :
    Walk (emit (M.regular j)) (M.slideRows j k) (emit (M.regular (j+k))) := by
  induction k generalizing j with
  | zero => exact .stop _
  | succ k ih =>
    rw [slideRows,List.range'_succ,List.map_cons,show j+(k+1)=j+1+k by omega]
    exact .push (M.oneSlide (by omega)) (ih _ (by omega))

theorem portion {M : Mark α} (h : Good a M) :
    Walk (emit (M.regular 2)) (M.slideRows 2 (M.A.length-3)) (emit (M.regular (M.A.length-1))) := by
  have := h.first
  have w := M.slideWalk 2 (M.A.length-3) (by omega)
  rwa [show 2+(M.A.length-3)=M.A.length-1 by omega] at w

theorem free (M : Mark α) (j k : ℕ) : ((M.slideRows j k).map Prod.snd).sum=0 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [slideRows,List.range'_succ,List.map_cons,List.map_cons,List.sum_cons]
    exact Nat.zero_add _ |>.trans (ih _)

end Barrier.Lap.Mark

