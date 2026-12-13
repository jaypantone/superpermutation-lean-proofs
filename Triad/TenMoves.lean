import Triad.Column
import Triad.Passage
import Mathlib.Tactic.FinCases

/-! Literal ten-row path, starting one slide before the hook. -/
namespace Barrier.Lap.Ten
open Passage
variable {α : Type} (x y a b c d : α) (R : List α)

def picture : Time → List α
  | 0 => a::y::b::c::d::(R++[x])
  | 1 => y::b::c::d::(R++[a,x])
  | 2 => b::c::d::(R++[a,y,x])
  | 3 => c::d::(R++[a,y,b,x])
  | 4 => x::c::d::(R++[a,b,y])
  | 5 => c::d::(R++[a,b,x,y])
  | 6 => d::(R++[a,b,x,c,y])
  | 7 => y::d::(R++[a,b,c,x])
  | 8 => d::(R++[a,b,c,y,x])
  | _ => R++[a,b,c,y,d,x]

def toll (t : Time) : ℕ := if t=3 ∨ t=6 then 2 else 0
def row (t : Time) : Row α := (picture x y a b c d R t,toll t)
def list := (List.finRange 10).map (row x y a b c d R)

theorem walk (e : α) (S : List α) :
    Walk (a::y::b::c::d::e::(S++[x])) (list x y a b c d (e::S))
      (S++[a,b,c,y,d,e,x]) := by
  have w := Walk.push (Step.slide e (S++[a,b,c,y,d]) x) (.stop _)
  have w := Walk.push (Step.slide d (e::(S++[a,b,c,y])) x)
    (by simpa using w : Walk (e::(S++[a,b,c,y])++[d,x])
      [(e::(S++[a,b,c,y,d,x]),0)] (S++[a,b,c,y,d,e,x]))
  have w := Walk.push (Step.slide y (d::e::(S++[a,b,c])) x) (by simpa using w)
  have w := Walk.push (Step.turn (d::e::(S++[a,b])) x c y) (by simpa using w)
  have w := Walk.push (Step.slide c (d::e::(S++[a,b,x])) y) (by simpa using w)
  have w := Walk.push (Step.slide x (c::d::e::(S++[a,b])) y) (by simpa using w)
  have w := Walk.push (Step.turn (c::d::e::(S++[a])) y b x) (by simpa using w)
  have w := Walk.push (Step.slide b (c::d::e::(S++[a,y])) x) (by simpa using w)
  have w := Walk.push (Step.slide y (b::c::d::e::(S++[a])) x) (by simpa using w)
  have w := Walk.push (Step.slide a (y::b::c::d::e::S) x) (by simpa using w)
  simpa [list,List.finRange_succ,row,picture,toll] using w

theorem cost : ((list x y a b c d R).map Prod.snd).sum=4 := by
  simp [list,List.finRange_succ,row,toll]

end Barrier.Lap.Ten

