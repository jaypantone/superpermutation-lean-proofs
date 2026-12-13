import Triad.Network

/-! Read the pieces of a network without paying an extra
circumference to close a cycle. -/
namespace Barrier.Lift.Network
noncomputable section
open Paths Paths.Part Assemble
open scoped Classical

variable {E X α : Type} {g : ℕ} {β : ℕ → Type} {o : α} {a : List α}
  {F : Fleet α β} {R : Relays β g} {L : List E} {N : Network E X α g}
  {M : List (Part E X)}

def leg (N : Network E X α g) (P : Part E X) : Leg α :=
  ⟨(N.port P.a).1,spanRows (N.trips P.edges),(N.port P.b).1,P.loose⟩

theorem to_events (N : Network E X α g) (M : List (Part E X)) :
    events (M.map N.leg)=spanRows (N.trips (M.flatMap edges)) := by
  simp only [events,List.flatMap_map,leg,spanRows,trips,List.flatMap_assoc]

theorem to_open (N : Network E X α g) (M : List (Part E X)) :
    unjoined (M.map N.leg)=openCount M := by
  rw [unjoined,openCount,List.map_map]
  rfl

variable (h : Good F R a o N L)
include h

theorem Good.journey {P : Part E X} (v : P.ok N.s N.t) (w : ∀ e∈P.edges, e∈L) :
    (N.leg P).Legal a ∧
    (a.length-1)*(N.trips P.edges).length≤
      (spanRows (N.trips P.edges)).length+(a.length-1)*(wraps (N.trips P.edges)+P.loose.toNat) ∧
    ((spanRows (N.trips P.edges)).map Prod.snd).sum=charge (N.trips P.edges) := by
  have r : ∀ T∈N.trips P.edges, Eligible F R a o T := by
    intro T m
    obtain ⟨e,p,f⟩ := List.mem_flatMap.mp m
    exact h.allowed (List.mem_flatMap.mpr ⟨e,w _ p,f⟩)
  have k := h.connected v.2 w
  obtain ⟨f,g⟩ := k.leg (h.occupied v.1 w) r (b:=P.loose) (by
    intro t; exact congrArg N.port (by simpa [loose] using t))
  exact ⟨f,g,(k.account r).2.1⟩

theorem Good.all_legs (v : ∀ p∈M, p.ok N.s N.t) (w : ∀ e∈M.flatMap edges, e∈L) :
    (∀ J∈M.map N.leg, J.Legal a) ∧
    (a.length-1)*(N.trips (M.flatMap edges)).length≤
      (spanRows (N.trips (M.flatMap edges))).length+
        (a.length-1)*(wraps (N.trips (M.flatMap edges))+openCount M) ∧
    ((spanRows (N.trips (M.flatMap edges))).map Prod.snd).sum=charge (N.trips (M.flatMap edges)) := by
  induction M with
  | nil => exact ⟨by simp,by simp [trips],rfl⟩
  | cons P M ih =>
    obtain ⟨r,s,t⟩ := ih (fun _ m => v _ (List.mem_cons_of_mem _ m))
      (fun _ m => w _ (List.mem_append_right _ m))
    obtain ⟨x,y,z⟩ := h.journey (v _ List.mem_cons_self) (fun _ e => w _ (List.mem_append_left _ e))
    refine ⟨List.forall_mem_cons.mpr ⟨x,r⟩,?_⟩
    let A := N.trips P.edges
    let B := N.trips (M.flatMap edges)
    rw [show N.trips ((P::M).flatMap edges)=A++B by simp [A,B,trips],
      show spanRows (A++B)=spanRows A++spanRows B by simp [spanRows],
      show wraps (A++B)=wraps A+wraps B by simp [wraps],
      show charge (A++B)=charge A+charge B by simp [charge],
      show openCount (P::M)=P.loose.toNat+openCount M by simp [openCount],
      List.length_append,List.length_append,List.map_append,List.sum_append,z,t]
    refine ⟨?_,rfl⟩
    simp only [A,B,Nat.mul_add] at s y ⊢
    omega

end
end Barrier.Lift.Network

