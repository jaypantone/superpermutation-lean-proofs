import Triad.TenCuts
import Triad.ShiftMark
import Triad.MiddleMoves

/-! Connect each shifted mark by actual F and S moves to the next one,
keeping all ten columns aligned with the circular cuts. -/
namespace Barrier.Lap.Mark
open Passage
variable {α : Type} {a : List α} {M N : Mark α}
  {A B C D E : α} {F T : List α}

def start (M : Mark α) := emit (M.regular 2)
def approach (M : Mark α) := emit (M.regular (M.A.length-1))

theorem approach_eq (u : M.A=F++[A]) (v : M.B=B::C::D::E::T) :
    M.approach=.inl A::tag M.y::.inl B::.inl C::.inl D::.inl E::
      (old T++tag M.z::(emit M.rest++old F++[tag M.x])) := by
  rw [approach,regular_emit,u,v]
  simp
  rfl

theorem next_start (h : Good a M) (g : Good a N) (e : N.id=M.id.next M.A.length)
    (u : M.A=F++[A]) (v : M.B=B::C::D::E::T) :
    N.start=old T++tag M.z::(emit M.rest++old F++
      [.inl A,.inl B,.inl C,tag M.y,.inl D,.inl E,tag M.x]) := by
  have p := next_packet h g e
  rw [pkt,moved,v,u] at p
  obtain ⟨l,w⟩ := List.cons.inj p
  have x : N.x=M.x := congrArg Id.x e
  obtain ⟨d,k⟩ := Prod.mk.inj l
  rw [start,regular,show (N.B,N.z)::(N.rest++[(N.A.take 2,N.x)])=
    ((N.B,N.z)::N.rest)++[(N.A.take 2,N.x)] by rfl,w,d,x,k]
  simp [emit,old]

structure Gate (M N : Mark α) (rows : Time → Passage.Row (Letter α)) : Prop where
  legal : Walk M.approach ((List.finRange 10).map rows) N.start
  shown : ∀ i, List.IsRotated (emit (M.hook i)) (rows i).1
  bill : (((List.finRange 10).map rows).map Prod.snd).sum=4

theorem gate (h : Good a M) (g : Good a N) (e : N.id=M.id.next M.A.length) :
    ∃ rows, Gate M N rows := by
  have := h.first
  have := h.second
  obtain ⟨F,A,u⟩ : ∃ F A, M.A=F++[A] := by
    cases z : M.A using List.reverseRecOn with
    | nil => simp_all
    | append_singleton F A => exact ⟨_,_,rfl⟩
  obtain ⟨B,C,D,E,T,v⟩ : ∃ B C D E T, M.B=B::C::D::E::T := by
    generalize z : M.B=b at *
    cases b with
    | nil => simp at *
    | cons b l =>
      cases l with
      | nil => simp at *
      | cons c l =>
        cases l with
        | nil => simp at *
        | cons d l =>
          cases l with
          | nil => simp at *
          | cons e l => exact ⟨_,_,_,_,_,rfl⟩
  let S := old T++tag M.z::(emit M.rest++old F)
  refine ⟨Ten.row (tag M.x) (tag M.y) (.inl A) (.inl B) (.inl C) (.inl D) (.inl E::S),
    ?_,fun i => hook_alignment u (S:=E::T) v i,Ten.cost _ _ _ _ _ _ _⟩
  rw [approach_eq u v,next_start h g e u v]
  have w := Ten.walk (tag M.x) (tag M.y) (.inl A) (.inl B) (.inl C) (.inl D) (.inl E) S
  simpa [S,Ten.list] using w

end Barrier.Lap.Mark

