import Triad.AddressSize

/-! Two noninterfering groups of temporary slots, both below the
common cut of any two adjacent levels. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem note_limit {r : Record} (t : inRange h j r) : short (code r) (j+41) := by
  cases r with
  | none => exact fun _ _ => rfl
  | some n =>
    have e := (t n rfl).2.2
    exact fun i u => support n (by omega)

theorem note_space (x : Badge.Good (stock K c) X) (i : ℕ) :
    short (records X i) (X.place.level+41) ∧ short (stubs X i) (X.place.level+41) := by
  obtain ⟨p,r,e⟩ := x.copies
  unfold records stubs Copies.logs Copies.receipts
  constructor
  · split
    · exact note_limit p
    split
    · exact note_limit r
    exact fun _ _ => rfl
  split
  · exact note_limit e
  exact fun _ _ => rfl

theorem temp_size (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    short (temporary X) (start d (max 1 (X.place.level-1))) := by
  have h := (range_place a x).2.1
  have v := a.lower _ h
  have l : X.place.level+41 ≤ 3*b X.place.level+1 := by omega
  exact (short_weave (sig_fit a x) (fun i => ((note_space x i).1).extend l)
    (fun i => ((note_space x i).2).extend l)).extend (a.overlay _ h)

theorem Sized.sufficient (a : Sized K c d b) : Sufficient (stock K c) d := by
  intro X x j r
  obtain ⟨l,t,h⟩ := r
  refine ⟨address_size a x,?_,(temp_size a x).extend (start_mono d (by omega))⟩
  intro i u
  rw [address,place_zero a x (by omega),trits_zero]

def lines (H : ℕ) (d : Width) := rangeSet (range (H+1)) (fun i => strings (d i)) 0

theorem lines_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    combine d (address X) (temporary X)∈lines c.H d := by
  refine in_range.mpr ⟨?_,?_⟩
  · intro i _
    exact string_mem.mpr fun k t => ite_eq_right (not_lt.mpr t)
  intro i h
  rw [mem_range] at h
  have r := (range_place a x).2.1
  have w : max 1 (X.place.level-1) ≤ i := by omega
  funext k
  have t := temp_size a x (start d i+k) ((start_mono d w).trans (by omega))
  simp only [combine,address,far_zero a x (by omega : c.H < i),trits_zero,t,Pi.zero_apply,add_zero,ite_self]

end
end Barrier.Lift.Wiring

