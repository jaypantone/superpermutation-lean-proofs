import Triad.WindowSet

/-! Finite sets of registers closed under the prescribed affine
operations, including sets with nonzero default coordinates. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset

variable {ι B C : Type*} [AddCommGroup B] [Module Digit B] [AddCommGroup C] [Module Digit C]
  {I : Finset ι} {S : Finset B} {T : Finset C} {x : B} {y : C} {v : ι → Finset B} {g : ι → B}

def closedUnder (S : Finset B) (u : B) := ∀ x∈S, ∀ a : Digit, x-a • u∈S

structure Flat (S : Finset B) : Prop where
  room : S.Nonempty
  diff : ∀ x∈S, ∀ y∈S, closedUnder S (y-x)

theorem closedUnder.prod (a : closedUnder S x) (b : closedUnder T y) :
    closedUnder (S ×ˢ T) (x,y) := by
  intro z h k
  obtain ⟨u,v⟩ := mem_product.mp h
  exact mem_product.mpr ⟨a _ u k,b _ v k⟩

theorem closedUnder.zero : closedUnder S 0 := fun x e a => by simpa using e

theorem Flat.prod (a : Flat S) (b : Flat T) : Flat (S ×ˢ T) := by
  refine ⟨a.room.product b.room,?_⟩
  intro z c w d
  obtain ⟨l,r⟩ := mem_product.mp c
  obtain ⟨s,t⟩ := mem_product.mp d
  exact (a.diff _ l _ s).prod (b.diff _ r _ t)

theorem Flat.family (a : ∀ i∈I, Flat (v i)) : Flat (rangeSet I v g) := by
  constructor
  · rw [←card_pos,range_card]
    exact prod_pos fun i e => card_pos.mpr (a i e).room
  intro x r y s z t k
  obtain ⟨u,o⟩ := in_range.mp r
  obtain ⟨p,q⟩ := in_range.mp s
  obtain ⟨l,h⟩ := in_range.mp t
  refine in_range.mpr ⟨fun i m => (a i m).diff _ (u i m) _ (p i m) _ (l i m) k,?_⟩
  intro i m
  rw [Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,q _ m,o _ m,h _ m,sub_self,smul_zero,sub_zero]

theorem Flat.all [Fintype B] : Flat (univ : Finset B) :=
  ⟨univ_nonempty,fun _ _ _ _ _ _ _ => mem_univ _⟩

theorem Flat.padSet [Fintype B] : Flat (pad (B:=B) I) := Flat.family (fun _ _ => Flat.all)

theorem Flat.step (a : Flat S) (u : (0 : B)∈S) (h : x∈S) : closedUnder S x := by
  simpa only [sub_zero] using a.diff _ u _ h

theorem Flat.strings (n : ℕ) : Flat (strings n) := Flat.padSet

end
end Barrier.Lift.Wiring

