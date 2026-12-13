import Triad.TenMoves
import Triad.NearRead

namespace Barrier.Lap
open Hooks

namespace Ten
variable {α : Type} (x y a b c d : α) (R : List α)

def cut (i : Time) :=
  let t := [a,b,c,d]
  (t.drop (lead i)).take (across i) ++ [if direct i then y else x] ++
    t.drop (lead i+across i) ++ R ++ t.take (lead i) ++ [if direct i then x else y]

theorem align (i : Time) :
    List.IsRotated (cut x y a b c d R i) (picture x y a b c d R i) := by
  fin_cases i <;> simp [cut,lead,across,direct,picture] <;>
    first | exact List.IsRotated.refl _
          | (refine ⟨1,?_⟩; simp [List.rotate_cons_succ]; done)
          | (refine ⟨2,?_⟩; simp [List.rotate_cons_succ])

theorem old_take (u v : List α) (n : ℕ) (h : n≤u.length) :
    old ((u++v).take n)=(old u).take n := by
  simp [List.take_append_of_le_length h,old]

end Ten
namespace Mark
variable {α : Type} {M : Mark α} {P S : List α} {a b c d : α}

theorem hook_emit (A : M.A=P++[a]) (B : M.B=b::c::d::S) (i : Time) :
    emit (M.hook i)=Ten.cut (tag M.x) (tag M.y) (.inl a) (.inl b) (.inl c) (.inl d)
      (old S++tag M.z::(emit M.rest++old P)) i := by
  have one : M.localOld=[a,b,c,d]++S := by simp [localOld,A,B]
  have fin : M.A.take (M.A.length-1)=P := by simp [A]
  have h := column_lengths i
  have t : [(a:α),b,c,d].length=4 := rfl
  have z := List.take_append_of_le_length (l₂:=S)
    (by rw [List.length_drop];omega : across i≤([a,b,c,d].drop (lead i)).length)
  rw [hook_def,seam,emit_cons,emit_sum,emit_cons,mid,left,right,fin,one,
    List.drop_append_of_le_length (by omega),z,List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)]
  simp only [emit,Ten.cut,front,back,old,List.map_append,List.map_drop,List.map_take,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_assoc,
    List.cons_append,List.nil_append,tag]
  cases direct i <;> simp

theorem hook_alignment (A : M.A=P++[a]) (B : M.B=b::c::d::S) (i : Time) :
    List.IsRotated (emit (M.hook i))
      (Ten.picture (tag M.x) (tag M.y) (.inl a) (.inl b) (.inl c) (.inl d)
        (old S++tag M.z::(emit M.rest++old P)) i) := by
  rw [hook_emit A B]
  exact Ten.align _ _ _ _ _ _ _ i

end Mark
end Barrier.Lap

