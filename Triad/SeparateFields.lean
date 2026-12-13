import Triad.Display

/-! Disjointness after the phase levels have been recognized. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

variable {d : Width}

def near (i j : ℕ) := i≤j+1 ∧ j≤ i+1
def fitsAt (i j : ℕ) := 1≤j ∧ i≤j+1 ∧ j≤max 1 i

def Sufficient (A : Stock K c) (d : Width) := ∀ X, Badge.Good A X → ∀ j, fitsAt X.place.level j →
  SplitAt d j (address X) (temporary X)

theorem shown_short (X : Badge) : trimmed 2 (shown X) := by
  intro i l
  exact ite_eq_right (by unfold Face.parity;omega)

theorem logs_short (X : Badge) : trimmed 4 (records X) := by
  intro i l
  unfold records Copies.logs
  split_ifs <;> first | omega | rfl

theorem stubs_short (X : Badge) : trimmed 4 (stubs X) := by
  intro i l
  exact ite_eq_right (by omega)

theorem near.common (e : near i j) : ∃ k, fitsAt i k ∧ fitsAt j k := by
  unfold near at e
  exact ⟨max 1 (min i j),by unfold fitsAt;omega,by unfold fitsAt;omega⟩

theorem Difference.split (e : Difference c d X Y V W) (l : Sufficient A d)
    (a : Badge.Good A X) (b : Badge.Good A Y) (r : Badge.Good A V) (s : Badge.Good A W)
    (p : X.place.level=V.place.level) (q : Y.place.level=W.place.level)
    (adj : near V.place.level W.place.level) : SameStep c X Y V W := by
  obtain ⟨i,t,u⟩ := adj.common
  obtain ⟨base,h⟩ := Difference.iff.mp e
  obtain ⟨o,k⟩ := ((l _ b i (q.symm ▸ u)).sub (l _ a i (p.symm ▸ t))).read
    ((l _ s i u).sub (l _ r i t)) h
  simp only [temporary,weave_sub] at k
  obtain ⟨y,z,m⟩ := unweave ((shown_short _).sub (shown_short _)) ((logs_short _).sub (logs_short _))
    ((stubs_short _).sub (stubs_short _)) ((shown_short _).sub (shown_short _))
    ((logs_short _).sub (logs_short _)) ((stubs_short _).sub (stubs_short _)) k
  exact ⟨base,o,y,z,m⟩

theorem Sufficient.raw (l : Sufficient A d) (a : Badge.Good A X) (b : Badge.Good A Y)
    (p : X.place.level=Y.place.level) (e : printAt c d X=printAt c d Y) :
    address X=address Y ∧ shown X=shown Y ∧ records X=records Y ∧ stubs X=stubs Y := by
  obtain ⟨i,t,_⟩ := near.common (show near X.place.level X.place.level from ⟨by omega,by omega⟩)
  have h : combine d (address X) (temporary X)=combine d (address Y) (temporary Y) :=
    congrArg (fun a : Display => a.2.2.2) e
  obtain ⟨o,k⟩ := (l _ a i t).read (l _ b i (p ▸ t)) h
  exact ⟨o,unweave (shown_short _) (logs_short _) (stubs_short _) (shown_short _) (logs_short _)
    (stubs_short _) k⟩

end
end Barrier.Lift.Wiring

