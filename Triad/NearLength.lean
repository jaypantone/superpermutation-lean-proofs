import Triad.Ordinary

namespace Barrier.Lap.Mark
open Hooks
variable {α : Type} {M : Mark α} {a : List α}

def left (M : Mark α) (i : Time) :=
  M.A.take (M.A.length-1) ++ M.localOld.take (lead i)
def mid (M : Mark α) (i : Time) :=
  (M.localOld.drop (lead i)).take (across i)
def right (M : Mark α) (i : Time) :=
  M.localOld.drop (lead i+across i)

theorem hook_def (M : Mark α) (i : Time) :
    M.hook i=seam (M.mid i) (M.left i) M.x M.y i ((M.right i,M.z)::M.rest) := rfl

theorem partition (M : Mark α) (i : Time) : M.left i++(M.mid i++M.right i)=M.A++M.B := by
  rw [left,mid,right,← List.drop_drop,List.take_append_drop,List.append_assoc,List.take_append_drop,
    localOld,← List.append_assoc,List.take_append_drop]

variable (h : Good a M)
include h

theorem window_size : M.localOld.length=M.B.length+1 := by
  have := h.first
  rw [localOld,List.length_append,List.length_drop]
  omega

theorem lengths (i : Time) :
    (M.left i).length=M.A.length-1+lead i ∧
    (M.mid i).length=across i ∧
    (M.right i).length+(lead i+across i)=M.B.length+1 := by
  have := column_lengths i
  have := h.second
  simp only [left,mid,right,List.length_append,List.length_drop,List.length_take,window_size h]
  omega

theorem apart (i : Time) : 2≤(M.left i).length ∧ 2≤(M.right i).length := by
  have := lengths h i
  have := column_lengths i
  have := h.first
  have := h.second
  omega

theorem close (i : Time) : Close (M.hook i) := by
  rw [hook_def]
  have l := (lengths h i).2.1
  have := column_lengths i
  refine ⟨_,_,_,rfl,by omega,?_⟩
  intro c m
  rw [List.mem_append,List.mem_cons,List.mem_singleton] at m
  rcases m with (rfl|u)|rfl
  · exact (apart h i).2
  · exact h.sparse _ u
  exact (apart h i).1

theorem hook_body (i : Time) : body (M.hook i)=a.rotate (M.time i) := by
  have key : body M.pkt=M.left i++(M.mid i++(M.right i++body M.rest)) := by
    rw [← List.append_assoc (M.mid i),← List.append_assoc (M.left i),partition]
    simp [pkt]
  rw [hook_def,seam,body_cons,body_sum,body_cons,time,Nat.add_assoc,← (lengths h i).1,
    ← List.rotate_rotate,← h.offset,key,List.rotate_append_length_eq]
  simp [body]

theorem onHook (i : Time) : On a (M.time i) (M.hook i) := by
  refine ⟨hook_body h i,?_,?_⟩
  · simp [hook_def,seam,h.size]
  intro j
  have f := h.full j
  simp only [here,pkt,names_cons,List.mem_cons] at f
  cases e : direct i <;> simp [hook_def,seam,front,back,e,names] at f ⊢ <;> tauto

end Barrier.Lap.Mark

