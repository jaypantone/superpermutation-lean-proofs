import Triad.SharedPort

/-! No need to assume existence, disjointness, coverage or cost
bounds for full walks. Supply projected data and root estimates. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}
variable {u v w : Port α} {l : Fin g} {E Y : Edge α g} {d : Dart (Point α g) g}
  {A : Trace (Point α g) g} {K : List (Trip α g)} {L : List (Edge α g)}

namespace Roster

def weight (L : List (Edge α g)) := (L.map (fun E => E.track+2)).sum
def countEnds (L : List (Edge α g)) := excess Edge.s Edge.t L

open Assemble
variable {c : ℕ}

theorem report (h : Roster F R a o B L) (e : o∈a) (d : DisjointRuns R)
    (rare : a.length^8*((losses F R a o).card+countEnds L) ≤ c*volume a.length)
    (first : a.length^2*weight L ≤ c*volume a.length) : ∃ ls y, Report a ls y c := by
  obtain ⟨p⟩ := h.assign
  obtain ⟨f,z⟩ := p.graph h
  exact Network.verified h.nodup e z (p.cover h f) d rare first

end Roster
end
end Barrier.Lift

