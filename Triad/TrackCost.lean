import Triad.Noncrossing

/-! At every exit, the intervening list is paid from the outside
occupancy of this gap. The whole batch uses a fixed occupation vector. -/
namespace Barrier.Lift
noncomputable section
open Passage Tracks Gap Finset
open scoped Classical
variable {α : Type} {β : ℕ → Type} {g i : ℕ}
  {M : Mask g} {F : Fleet α β} {R : Relays β g} {o : α}

namespace Fleet

def load (F : Fleet α β) (i : ℕ) (W : Gaps α g) :=
  total (Policy.occupancy (F.data W)) ((range F.count).erase i)

theorem demand (F : Fleet α β) (s : List α)
    (e : ∀ x∈s, F.anchor x=false) (z : s.filter (F.belongs i)=[]) :
    s.length≤∑ j∈(range F.count).erase i, (s.filter (F.belongs j)).length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    have w := List.filter_eq_nil_iff.mp z
    obtain ⟨j,l,p⟩ := F.cover _ (e x List.mem_cons_self)
    have a : j≠i := fun t => w _ List.mem_cons_self (t ▸ p)
    let f := fun j => if F.belongs j x then 1 else 0
    have h : 1≤∑ j∈(range F.count).erase i, f j := by
      have t := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨a,mem_range.mpr l⟩)
      simpa only [f,p,ite_true] using t
    have r (k : ℕ) :
        ((x::s).filter (F.belongs k)).length=(s.filter (F.belongs k)).length+f k := by
      unfold f
      by_cases u : F.belongs k x=true <;> simp [u]
    simp only [r,sum_add_distrib,List.length_cons]
    exact Nat.add_le_add (ih (fun _ m => e _ (List.mem_cons_of_mem _ m))
      (List.filter_eq_nil_iff.mpr (fun _ m => w _ (List.mem_cons_of_mem _ m)))) h

theorem load_at {T : Trip α g} (h : T.Valid F.anchor (F.belongs i) o) :
    T.toPair.r.length≤F.load i T.W T.j := by
  have w (x : α) (r : x∈T.toPair.r) : F.anchor x=false := by
    apply h.clean.2 T.j
    rw [h.target.eq,Pair.text,frame]
    simp [r]
  apply (F.demand _ w h.target.r).trans
  apply sum_le_sum
  intro j _
  rw [Policy.occupancy,size,population,project,h.target.eq,Pair.text,frame]
  rw [List.filter_append,List.length_append]
  apply le_trans _ (Nat.le_add_left _ _)
  exact (List.IsInfix.sublist (show T.toPair.r <:+:
    T.toPair.a :: (T.toPair.r ++ T.toPair.b :: T.toPair.q) from
      ⟨[T.toPair.a],_,rfl⟩) |>.filter (F.belongs j)).length_le

end Fleet

theorem Contest.Claim.cost {C : Contest β g} {W : Gaps α g} (h : C.Claim F.count i M (F.data W))
    (S : Finset (Fin g)) (e : ∀ k∈S, M k=0) : ∑ k∈S, F.load i W k ≤ i+1 := by
  obtain ⟨_,Z,_,r,d,_⟩ := h
  subst M
  apply Nat.le_trans _ ((C.policy F.count).cost Z i _ S e)
  apply sum_le_sum
  intro k _
  unfold Fleet.load total
  apply sum_le_sum
  intro j hj
  rw [Policy.occupancy,Policy.occupancy,d _ (mem_erase.mp hj).1]

end
end Barrier.Lift

