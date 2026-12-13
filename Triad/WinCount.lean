import Triad.WinPoint
import Triad.FromGraph

/-! All admitted points except boundary defects are sources of
trips. At most one circumference can be inserted at each point.
The endpoint count needs no bound on the number of cycles. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Paths Assemble

variable {α E : Type} {β : ℕ → Type} {a D : List α} {o : α} {g i c : ℕ}
  {F : Fleet α β} {R : Relays β g} {L : List E}
  {N : Network E (Point α g) α g}

def Wins (F : Fleet α β) (R : Relays β g) (D : List α) :=
  ∃ A Z i, D=word A Z ∧ Clean F.anchor A Z ∧ R.lead F.count (F.data Z)=some i

def losses (F : Fleet α β) (R : Relays β g) (a : List α) (o : α) :=
  (orders a o).filter (fun D => ¬ Wins F R D)

theorem Wins.fixed {A : Plan α g} {Z : Gaps α g} (h : Clean F.anchor A Z) :
    Wins F R (word A Z) ↔ ∃ i, R.lead F.count (F.data Z)=some i := by
  constructor
  · rintro ⟨B,U,i,e,p,k⟩
    obtain ⟨rfl,rfl⟩ := h.unique p e
    exact ⟨i,k⟩
  rintro ⟨i,w⟩
  exact ⟨_,_,_,rfl,h,w⟩

namespace Network

def ends (N : Network E (Point α g) α g) (L : List E) :=
  ((L.map N.t).toFinset \ (L.map N.s).toFinset) ∪
  ((L.map N.s).toFinset \ (L.map N.t).toFinset)

def sites (N : Network E (Point α g) α g) (L : List E) :=
  N.ends L ∪ ((N.trips L).map Trip.point).toFinset

def Covers (F : Fleet α β) (R : Relays β g) (a : List α) (o : α)
    (N : Network E (Point α g) α g) (L : List E) :=
  ∀ P i M, Point.Admitted F R a o P i M → P∈N.sites L

theorem Good.capacity (h : Good F R a o N L) :
    (N.sites L).card≤2*excess N.s N.t L+(N.trips L).length := by
  unfold sites ends
  refine (card_union_le _ _).trans (Nat.add_le_add (le_trans (card_union_le _ _) ?_)
    ((List.toFinset_card_le _).trans (by simp)))
  rw [two_mul]
  exact Nat.add_le_add le_rfl (reverse_excess h.starts h.stops).ge

theorem Good.missing (n : a.Nodup) (e : o∈a) (h : Good F R a o N L)
    (t : Covers F R a o N L) :
    volume a.length ≤ (losses F R a o).card+2*(a.length-1)*excess N.s N.t L+
      (a.length-1)*(N.trips L).length := by
  have p : orders a o ⊆ losses F R a o ∪ (N.sites L).biUnion (Point.rows a.length) := by
    intro D m
    by_cases b : Wins F R D
    · obtain ⟨A,Z,i,rfl,u,v⟩ := b
      obtain ⟨q,r⟩ := (mem_orders e).mp m
      obtain ⟨P,d,w⟩ := winner_point n r u q v
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨P,t _ _ _ d,w⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,b⟩))
  rw [← orders_card n e,add_assoc]
  refine (card_le_card p).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_biUnion_le_card_mul _ _ _ (fun P _ => Point.size P _)).trans ?_
  exact (Nat.mul_le_mul_right _ h.capacity).trans (le_of_eq (by ring))

theorem verified (n : a.Nodup) (e : o∈a) (h : Good F R a o N L)
    (t : Covers F R a o N L) (d : DisjointRuns R)
    (rare : a.length^8*((losses F R a o).card+excess N.s N.t L) ≤ c*volume a.length)
    (first : a.length^2*N.weight L ≤ c*volume a.length) :
    ∃ ls y, Report a ls y c := by
  obtain ⟨ls,b⟩ := h.report d (h.missing n e t) rare first
  exact ⟨ls,_,b⟩

end Network
end
end Barrier.Lift

