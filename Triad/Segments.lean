import Triad.SortRank

/-! Allocate consecutive segments of unequal lengths in any given
order after a fixed number of initially unused positions. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {ι : Type*} {S : Finset ι} {f n : ι → ℕ} {x y z : ι} {a b r g : ℕ}

def earlier (S : Finset ι) (f : ι → ℕ) (x : ι) := S.filter (fun y => number S f y<number S f x)
def beginAt (S : Finset ι) (f n : ι → ℕ) (r : ℕ) (x : ι) := r+∑ y∈earlier S f x, n y

def tiles (S : Finset ι) (f n : ι → ℕ) (r g : ℕ) (x : ι) : Finset (Fin g) :=
  univ.filter (fun a => x∈S ∧ beginAt S f n r x≤a.val ∧ a.val<beginAt S f n r x+n x)

variable {i j : Fin g}

theorem tiles_mem : i∈tiles S f n r g x ↔
    x∈S ∧ beginAt S f n r x≤ i.val ∧ i.val<beginAt S f n r x+n x := by simp [tiles]

theorem starts (p : i∈tiles S f n r g x) : r≤ i.val := (Nat.le_add_right _ _).trans (tiles_mem.mp p).2.1

theorem enough {V : Finset ι} (h : insert x (earlier S f x)⊆V) :
    beginAt S f n r x+n x≤r+∑ y∈V, n y := by
  have e := sum_le_sum_of_subset (f:=n) h
  have w : x∉earlier S f x := by simp [earlier]
  rw [sum_insert w] at e
  unfold beginAt
  omega

theorem tiling (h : i∈tiles S f n r g x) (k : j∈tiles S f n r g y)
    (l : number S f x<number S f y) : i < j := by
  obtain ⟨p,_,t⟩ := tiles_mem.mp h
  have v : insert x (earlier S f x)⊆earlier S f y := by
    rw [insert_subset_iff]
    refine ⟨mem_filter.mpr ⟨p,l⟩,?_⟩
    intro z q
    obtain ⟨a,b⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨a,b.trans l⟩
  exact Nat.lt_of_lt_of_le t ((enough v).trans (tiles_mem.mp k).2.1)

theorem apart (h : i∈tiles S f n r g x) (k : i∈tiles S f n r g y) : x=y := by
  rcases lt_trichotomy (number S f x) (number S f y) with l|l|l
  · exact (lt_irrefl _ (tiling h k l)).elim
  · exact number_inj (tiles_mem.mp h).1 (tiles_mem.mp k).1 l
  exact (lt_irrefl _ (tiling k h l)).elim

theorem ordered (h : i∈tiles S f n r g x) (k : j∈tiles S f n r g y) (l : f x<f y) : i < j :=
  tiling h k (numbers (tiles_mem.mp h).1 (tiles_mem.mp k).1 l)

theorem exact_size (h : r+∑ y∈S, n y≤g) (p : x∈S) : (tiles S f n r g x).card=n x := by
  have l : beginAt S f n r x+n x≤g :=
    (enough (insert_subset_iff.mpr ⟨p,filter_subset _ _⟩)).trans h
  let z : Fin (n x) → Fin g := fun a => ⟨beginAt S f n r x+a.val,by omega⟩
  have t : Function.Injective z := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have e : tiles S f n r g x=univ.image z := by
    ext i
    rw [tiles_mem,mem_image]
    constructor
    · rintro ⟨_,a,b⟩
      exact ⟨⟨i.val-beginAt S f n r x,by omega⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le a)⟩
    rintro ⟨a,_,rfl⟩
    exact ⟨p,Nat.le_add_right _ _,Nat.add_lt_add_left a.isLt _⟩
  rw [e,card_image_of_injective _ t,card_univ,Fintype.card_fin]

end
end Barrier.Lift.Layout

