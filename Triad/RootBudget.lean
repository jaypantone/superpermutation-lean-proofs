import Triad.Retained

/-! Deterministic domination by events on individual rooted
stationary orders, before any probabilities are taken. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Assemble
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m r c : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {L : List (Edge α g)} {E : Edge α g}

def totalFaults (F : Fleet α β) (a : List α) (o : α) (B : Catalogue β g) :=
  ∑ i∈range F.count, (failed F a o B i).card
def totalSweeps (F : Fleet α β) (R : Relays β g) (a : List α) (o : α) (B : Catalogue β g) :=
  ∑ i∈range F.count, (i+2)*(picked F R a o B i).card

namespace Roster
variable (h : Roster F R a o B L)
include h

theorem faults : countEnds L≤totalFaults F a o B := by
  apply le_trans _ (card_biUnion_le (s:=range F.count) (t:=failed F a o B))
  unfold countEnds Paths.excess
  apply card_le_card
  intro P p
  obtain ⟨q,r⟩ := mem_sdiff.mp p
  obtain ⟨E,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp q)
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (h.track m),h.failed_stop m
    (fun w => r (List.mem_toFinset.mpr w))⟩

theorem class_bound (i : ℕ) :
    (L.toFinset.filter (fun E => E.track=i)).card≤(picked F R a o B i).card := by
  refine card_le_card_of_injOn Edge.s ?_ ?_
  · intro E e
    obtain ⟨u,rfl⟩ := mem_filter.mp e
    exact h.picked_start (List.mem_toFinset.mp u)
  intro E e Y y w
  exact Edge.valid.start h.regular h.nodup
    (h.get (List.mem_toFinset.mp (mem_filter.mp e).1))
    (h.get (List.mem_toFinset.mp (mem_filter.mp y).1)) w

theorem sweeps : weight L≤totalSweeps F R a o B := by
  have t : ∀ E∈L.toFinset, E.track∈range F.count :=
    fun _ e => mem_range.mpr (h.track (List.mem_toFinset.mp e))
  unfold weight totalSweeps
  rw [← List.sum_toFinset _ h.once,← sum_fiberwise_of_maps_to t]
  apply sum_le_sum
  intro i _
  calc
    _ = ∑ _∈L.toFinset.filter (fun E => E.track=i), (i+2) :=
        sum_congr rfl (fun E e => by rw [(mem_filter.mp e).2])
    _ = (i+2)*(L.toFinset.filter (fun E => E.track=i)).card := by
        rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (h.class_bound _)
end Roster

theorem Catalogue.Regular.report (n : a.Nodup) (e : o∈a) (h : B.Regular R a.length)
    (d : DisjointRuns R)
    (rare : a.length^8*((losses F R a o).card+totalFaults F a o B) ≤ c*volume a.length)
    (first : a.length^2*totalSweeps F R a o B ≤ c*volume a.length) :
    ∃ ls y, Report a ls y c := by
  obtain ⟨L,b⟩ := Roster.make h n F o
  exact b.report e d ((Nat.mul_le_mul_left _ (Nat.add_le_add_left b.faults _)).trans rare)
    ((Nat.mul_le_mul_left _ b.sweeps).trans first)

end
end Barrier.Lift

