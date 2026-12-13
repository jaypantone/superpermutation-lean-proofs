import Triad.Journeys
import Triad.UniformEnd

/-! It suffices to produce good networks of sweeps, together with
the winner coverage and two estimates from the averaging argument. -/
namespace Barrier.Lift.Network
noncomputable section
open Paths Paths.Part Assemble
open scoped Classical

variable {E X α : Type} {g U c : ℕ} {β : ℕ → Type} {o : α} {a : List α}
  {F : Fleet α β} {R : Relays β g} {L : List E} {N : Network E X α g}

theorem Good.report (h : Good F R a o N L) (d : DisjointRuns R)
    (miss : volume a.length ≤ U+2*(a.length-1)*excess N.s N.t L+(a.length-1)*(N.trips L).length)
    (rare : a.length^8*(U+excess N.s N.t L) ≤ c*volume a.length)
    (first : a.length^2*N.weight L ≤ c*volume a.length) :
    ∃ ls, Report a ls (N.count L U) c := by
  obtain ⟨M,p,z,f⟩ := split N.s N.t L
  have perm : (N.trips (M.flatMap edges)).Perm (N.trips L) := f.flatMap_right N.jobs
  obtain ⟨r,s,t⟩ := h.all_legs p (fun _ e => f.mem_iff.mp e)
  have e := ends_le p z f h.stops
  have w := N.weight_ge L
  obtain ⟨u,b⟩ := h.cost (K:=L) (fun _ i => i)
  refine ⟨_,r,?_,?_,?_,miss,rare,first,?_,?_⟩
  · rw [to_events]
    exact distinct d (fun _ m => h.allowed (perm.mem_iff.mp m)) (perm.nodup_iff.mpr h.once)
  · rw [to_open]; exact e
  · rw [to_events,← show (N.trips L).length=(N.count L U).V from rfl,←perm.length_eq]
    apply s.trans
    refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_)) _
    · unfold wraps
      rw [(perm.map _).sum_eq]
      exact b.trans w
    exact e.trans (by simp [count]; omega)
  · rw [List.length_map]
    exact (Part.pieces p f h.period).trans (Nat.add_le_add (Nat.mul_le_mul_left _ e) w)
  rw [to_events,t,charge,(perm.map _).sum_eq]
  exact u

end
end Barrier.Lift.Network

