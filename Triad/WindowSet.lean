import Triad.AllTurns

/-! Supported finite families with possibly infinite ambient index
sets and arbitrary default values outside the selected coordinates. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset

variable {ι B : Type*} {S : Finset ι} {v : ι → Finset B} {f g : ι → B}

def fill (S : Finset ι) (g : ι → B) (x : ∀ i, i∈S → B) :=
  fun i => if h : i∈S then x i h else g i

def rangeSet (S : Finset ι) (v : ι → Finset B) (g : ι → B) :=
  (S.pi (β:=fun _ => B) v).image (fill S g)

theorem range_card (S : Finset ι) (v : ι → Finset B) (g : ι → B) :
    (rangeSet S v g).card=∏ i∈S, (v i).card := by
  rw [rangeSet,card_image_of_injective,card_pi]
  intro x y e
  funext i h
  simpa only [fill,dite_eq_left h] using congrFun e i

theorem in_range : f∈rangeSet S v g ↔ (∀ i∈S, f i∈v i) ∧ ∀ i∉S, f i=g i := by
  rw [rangeSet,mem_image]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨fun i l => by rw [fill,dite_eq_left l]; exact mem_pi.mp h _ l,
      fun i l => dite_eq_right l⟩
  rintro ⟨h,e⟩
  refine ⟨fun i _ => f i,mem_pi.mpr h,?_⟩
  funext i
  unfold fill
  split
  · rfl
  next l => exact (e _ l).symm

theorem default_mem (h : ∀ i∈S, g i∈v i) : g∈rangeSet S v g :=
  in_range.mpr ⟨h,fun _ _ => rfl⟩

def pad [Zero B] [Fintype B] (S : Finset ι) : Finset (ι → B) :=
  rangeSet S (fun _ => univ) 0

theorem pad_mem [Zero B] [Fintype B] :
    f∈pad S ↔ ∀ i∉S, f i=0 := by simp [pad,in_range]

theorem pad_card [Zero B] [Fintype B] (S : Finset ι) :
    (pad (B:=B) S).card=(Fintype.card B)^S.card := by simp [pad,range_card]

theorem pad_zero [Zero B] [Fintype B] (S : Finset ι) : (0 : ι → B)∈pad S :=
  pad_mem.mpr fun _ _ => rfl

def strings (n : ℕ) : Finset Stream := pad (range n)
theorem string_mem {x : Stream} {n : ℕ} : x∈strings n ↔ short x n := by
  simp only [strings,pad_mem,mem_range,not_lt,short]

@[simp] theorem strings_card (n : ℕ) : (strings n).card=3^n := by
  rw [strings,pad_card,card_range,ZMod.card]

theorem strings_zero (n : ℕ) : 0∈strings n := pad_zero _

end
end Barrier.Lift.Wiring

