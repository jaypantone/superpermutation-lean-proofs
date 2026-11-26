import Round4.BoundaryCrossings
import Mathlib.Order.Interval.Finset.Fin

namespace Round4.RendererRanks
open Finset Round4.Catalogue CoefficientTwoPrecision
open StationaryCircle StationaryUpdate
variable {M d r h D : Nat} [NeZero M] {α : Type} [DecidableEq α]

/-- Compute the reference from the private foreign guard sites and the
bare current slots only. The shared slot is excluded from the prefix. -/
def reference (q : Shape (d+1) M) (t : ZMod M) (j : Fin (d+2))
    (privateSites : Finset (Fin M)) (x : Fin M) : ℤ :=
  (x.val:ℤ)-(privateSites.filter (· < x)).card+
    (univ.filter (fun i => (((q i).val:ZMod M)+t).val<x.val ∧ i≠j)).card

omit [DecidableEq α] in
theorem background_prefix (F : Frame α d M) (keep : α → Bool) (privateSites : Finset (Fin M))
    (cut : ∀ s, keep (F.bg s)=true ↔ s∉privateSites) (x : Fin M) :
    (univ.filter (fun s => s.val<x.val ∧ keep (F.bg s)=true)).card+
      (privateSites.filter (· < x)).card=x.val := by
  let pre := Finset.Iio x
  have kept : univ.filter (fun s => s.val<x.val ∧ keep (F.bg s)=true)=pre.filter (·∉privateSites) := by
    ext i; simp only [mem_filter,mem_univ,mem_Iio,pre,true_and,cut]; rfl
  have removed : privateSites.filter (· < x)=pre.filter (fun s => ¬s∉privateSites) := by
    ext i; simp [pre,and_comm]
  rw [kept,removed,card_filter_add_card_filter_not,Fin.card_Iio]

omit [DecidableEq α] in
private theorem value_at_time (F : Frame α d M) (t : ZMod M) (δ : ℤ) (time : F.shift=t+δ) (i) :
    ((F.shape i).val:ZMod M)+t+((δ+(F.phase i).toNat:ℤ):ZMod M)=(F.cuts i).val := by
  rw [F.cuts_value,time]; push_cast; abel

/-- At a static foreign guard the actual erased rank is within four of
the unphased reference, uniformly over mobile insertions and seam crossings. -/
theorem static_reference (F : Frame α d M) (raw : RawGeometry r h F.shape) (keep : α → Bool)
    (privateSites : Finset (Fin M)) (j : Fin (d+2)) (x : Fin M) (t : ZMod M) (δ : ℤ)
    (cut : ∀ s, keep (F.bg s)=true ↔ s∉privateSites) (res : ∀ i, keep (F.res i)=true ↔ i≠j)
    (time : F.shift=t+δ) (span : |δ|+1≤(D:ℤ)) (room : 2*(D:ℤ)≤6*((1000000*r^2:Nat):ℤ)+20) :
    |(erasedRank keep (F.bg x) F.anchored:ℤ)-reference F.shape t j privateSites x|≤4 := by
  let e (i) := δ+((F.phase i).toNat:ℤ)
  have bound (i) : |e i|≤(D:ℤ) := by
    have bit : ((F.phase i).toNat:ℤ)≤1 := by cases F.phase i <;> decide
    apply (abs_add_le ..).trans; rw [abs_of_nonneg (by positivity : 0≤((F.phase i).toNat:ℤ))]; omega
  have stable := slot_count_stable raw t ((x.val:Nat):ZMod M) e bound (fun i => keep (F.res i)) room
  dsimp only at stable
  have val (i) : ((((F.shape i).val:ZMod M)+t+e i).val)=(F.cuts i).val := by
    rw [value_at_time F t δ time,ZMod.val_natCast_of_lt (F.cuts i).isLt]
  simp only [val,ZMod.val_natCast_of_lt x.isLt] at stable
  have convertSet : univ.filter (fun i => (((F.shape i).val:ZMod M)+t).val<x.val ∧ keep (F.res i)=true)=
      univ.filter (fun i => (((F.shape i).val:ZMod M)+t).val<x.val ∧ i≠j) := by ext; simp [res]
  rw [convertSet] at stable
  obtain ⟨b,le,actual⟩ := F.erased_prefix raw keep x (F.bg x) ((mem_block ..).mpr (Or.inr rfl))

  have old := background_prefix F keep privateSites cut x
  unfold reference
  have s := abs_le.mp stable
  rw [abs_le]; omega

/-- The reference for the shared resident can be its bare moving slot.
Deleting the private guards and inserting the current stationary slots
then costs at most their common cardinality plus two. -/
theorem shared_reference (F : Frame α d M) (raw : RawGeometry r h F.shape) (keep : α → Bool)
    (privateSites : Finset (Fin M)) (j : Fin (d+2)) (t : ZMod M) (δ : ℤ)
    (cut : ∀ s, keep (F.bg s)=true ↔ s∉privateSites) (few : privateSites.card≤d+2)
    (time : F.shift=t+δ) :
    ∃ u : ℤ, |u|≤(d:ℤ)+5 ∧ (erasedRank keep (F.res j) F.anchored:ZMod M)=
      (F.shape j).val+t+δ+u := by
  let x := F.cuts j
  obtain ⟨b,small,actual⟩ := F.erased_prefix raw keep x (F.res j) ((mem_block ..).mpr (Or.inl ⟨j,rfl,rfl⟩))
  let rank := erasedRank keep (F.res j) F.anchored
  let u := (rank:ℤ)-x.val+(F.phase j).toNat
  have old := background_prefix F keep privateSites cut x
  have lost : (privateSites.filter (· < x)).card≤d+2 := (card_filter_le ..).trans few
  have added : (univ.filter fun i => (F.cuts i).val<x.val ∧ keep (F.res i)=true).card≤d+2 :=
    (card_filter_le ..).trans (by simp)
  have bit : (F.phase j).toNat≤1 := by cases F.phase j <;> decide
  refine ⟨u,?_,?_⟩
  · rw [abs_le]; dsimp [u,rank]; omega
  · dsimp [u,rank,x]; push_cast; rw [F.cuts_value,time]; ring

end Round4.RendererRanks

