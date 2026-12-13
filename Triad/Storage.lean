import Triad.RecordSize

/-! The finite physical space and its compatibility with virtual
data and all the admissible affine shifts. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

def clocks (c : Config) (d : Width) := rangeSet (range c.k) (fun _ => strings (d c.H)) 0
def deck (K : Arity) (c : Config) (d : Width) : Finset Display :=
  (heads ×ˢ phaseDeck c.H) ×ˢ (lights K c.H ×ˢ univ) ×ˢ (clocks c d ×ˢ files c.H) ×ˢ lines c.H d

theorem flatDeck : Flat (deck K c d) := by
  have t (I : Finset ℕ) (f : ℕ → ℕ) :
      Flat (rangeSet I (fun i => strings (f i)) 0) :=
    Flat.family fun i _ => Flat.strings (f i)
  have p : Flat (phaseDeck c.H) := by
    unfold phaseDeck
    exact Flat.family (fun i _ => Flat.strings _)
  exact (Flat.padSet.prod p).prod ((Flat.padSet.prod Flat.all).prod
    (((t _ (fun _ => d c.H)).prod Flat.padSet).prod (t _ d)))

theorem clocks_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    counter c X.clock∈clocks c d := by
  refine in_range.mpr ⟨?_,?_⟩
  · intro i _
    exact string_mem.mpr (fits ((Nat.mod_lt _ c.pos).trans_eq a.chunk))
  intro i h
  have l := not_lt.mp (mt mem_range.mpr h)
  have t := x.clock.trans_le (Nat.pow_le_pow_right c.pos l)
  simp only [counter,Clock.chunk,Nat.div_eq_of_lt t,Nat.zero_mod,trits_zero,Pi.zero_apply]

theorem phases_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    park X.face X.B∈phaseDeck c.H := by
  rw [phaseDeck,in_range]
  constructor
  · intro i h
    unfold park
    split
    · exact strings_zero _
    exact string_mem.mpr (options_length x.B h)
  intro i h
  have p : i≠X.face.phase := by rintro rfl;exact h (stages_mem a x)
  rw [park,ite_eq_right p]
  have e : X.B∈options c.H := x.B
  rw [options,in_range] at e
  exact e.2 i h

theorem head_of {z : Marker.Label} (h : z.1<64) (l : z.2<kinds) : unit z∈heads := by
  have b : z∈times ×ˢ range kinds := mem_product.mpr ⟨mem_times.mpr h,mem_range.mpr l⟩
  refine pad_mem.mpr fun i u => ?_
  exact ite_eq_right (by rintro rfl;exact u b)

theorem deck_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    printAt c d X∈deck K c d := by
  have r : unit X.face.label∈heads := head_of (Nat.mod_lt _ (by decide)) (range_place a x).1
  rw [deck,printAt]
  simp only [mem_product]
  exact ⟨⟨r,phases_mem a x⟩,⟨x.light,mem_univ _⟩,⟨clocks_mem a x,x.file⟩,lines_mem a x⟩

theorem stable_extra : stable (deck K c d) spare := by
  have h : unit (0,0)∈heads := head_of (by decide) (by rw [kinds];decide)
  have t : Flat heads := Flat.padSet
  exact (t.step (pad_zero _) h).prod closedUnder.zero |>.prod closedUnder.zero

def space (a : Sized K c d b) : Space (stock K c) d where
  deck := deck K c d
  room := flatDeck.room
  write _ x := deck_mem a x
  extra := stable_extra
  diff := flatDeck.diff

end
end Barrier.Lift.Wiring

