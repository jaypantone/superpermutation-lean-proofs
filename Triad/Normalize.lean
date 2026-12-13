import Triad.TailPath

/-! Convert the unbounded job index used to reason about a tree
execution to the physical 64-value time register at the join. -/
namespace Barrier.Ledger
noncomputable section
open Marker
variable {x : Store} {s t H : ℕ} {R : File} {v w : Message} {mu : Digit}

theorem Correct.periodic (a : Correct x t v w) (e : t%64=s%64) : Correct x s v w := by
  constructor
  · intro n h
    simpa only [index,show (t+61)%64=(s+61)%64 by omega] using a.receipt n h
  · intro n h
    simpa only [index,show (t+63)%64=(s+63)%64 by omega] using a.latest n h
  intro n h
  simpa only [index,show (t+62)%64=(s+62)%64 by omega] using a.older n h

theorem normalized (a : ClosedPage H t R mu x) (e : t%64=s%64) :
    ClosedPage H s R mu x := by
  refine ⟨a.physical.periodic e,(Store.periodic x e.symm).trans a.view,?_⟩
  simp only [a.page,finalPage,obtain_clock R (show (t+63)%64=(s+63)%64 by omega),
    obtain_clock R (show (t+62)%64=(s+62)%64 by omega),
    obtain_clock R (show (t+61)%64=(s+61)%64 by omega)]

end
end Barrier.Ledger

