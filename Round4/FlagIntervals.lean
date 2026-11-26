import Round4.RepairProgram
import Quantitative.RepairIntervals
import Mathlib.Order.Interval.Finset.Nat

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals

/-- Select one cut for all labels and retained offsets using the number of
distinct occupied times. Many simultaneous flags cost only one time. -/
theorem common_cut {M r L : Nat} [NeZero M] (hr : 1 ≤ r)
    (flags : Finset (ZMod M × (Option Nat × Nat)))
    (budget : 100*r*(forbiddenCuts flags L).card ≤ M) :
    ∃ cut : ZMod M, ∀ e ∈ flags,
      4*r+4 < (e.1-cut).val ∧ (e.1-cut).val + (4*r+4) < M := by
  classical
  let times : Finset (ZMod M × Unit) := flags.image fun e => (e.1, ())
  have hs : times.image Prod.fst ⊆ forbiddenCuts flags L := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    simpa using mem_forbiddenCuts flags L f hf L (by omega)
  have hcard : times.card ≤ (forbiddenCuts flags L).card := by
    have hi : Function.Injective (Prod.fst : ZMod M × Unit → ZMod M) := by
      rintro ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ h; congr
    simpa only [Finset.card_image_of_injective _ hi] using Finset.card_le_card hs
  have hroom : (2*(4*r+4)+1)*times.card < M := by
    by_cases hz : times.card = 0
    · simpa [hz] using (NeZero.pos M)
    · calc
        _ < (100*r)*times.card := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ ≤ _ := (Nat.mul_le_mul_left _ hcard).trans budget
  obtain ⟨cut, _, hcut⟩ := exists_safe_cut times (4*r+4) hroom
  exact ⟨cut, fun e he => hcut (e.1, ()) (Finset.mem_image.mpr ⟨e, he, rfl⟩)⟩

/-- The endpoints here are physical flag times in the cut circle. -/
structure Band where
  first : Nat
  last : Nat
  ordered : first ≤ last

def Band.pad (L : Nat) (b : Band) : Finset Nat := Finset.Icc (b.first-L) (b.last+L)
def Band.contains (b : Band) (t : Nat) : Prop := b.first ≤ t ∧ t ≤ b.last
def Band.separated (L : Nat) (a b : Band) : Prop := a.last + 2*L + 1 < b.first

/-- Group adjacent padded flags. Every resulting interval is entirely paid
and successive intervals are strictly separated, including their pads. -/
theorem group_times (L : Nat) (paid : Finset Nat) (times : List Nat)
    (sorted : times.Pairwise (· ≤ ·))
    (hp : ∀ t ∈ times, Finset.Icc (t-L) (t+L) ⊆ paid) :
    ∃ bs : List Band, bs.Pairwise (Band.separated L) ∧
      (∀ b ∈ bs, b.first ∈ times ∧ b.last ∈ times ∧ b.pad L ⊆ paid) ∧
      ∀ t ∈ times, ∃ b ∈ bs, b.contains t := by
  induction times with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨hle, hs⟩ := List.pairwise_cons.mp sorted
    obtain ⟨bs, sep, hb, hc⟩ := ih hs (fun t ht => hp t (.tail _ ht))
    have single := hp t (.head _)
    let one : Band := ⟨t,t,le_rfl⟩
    by_cases gap : ∀ b ∈ bs, Band.separated L one b
    · refine ⟨one :: bs, List.pairwise_cons.mpr ⟨gap, sep⟩, ?_, ?_⟩
      · intro b he
        rcases List.mem_cons.mp he with rfl | h
        · exact ⟨.head _, .head _, single⟩
        · obtain ⟨x,y,z⟩ := hb b h
          exact ⟨.tail _ x, .tail _ y, z⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact ⟨one, .head _, le_rfl, le_rfl⟩
        · obtain ⟨b, hmem, cover⟩ := hc x h
          exact ⟨b, .tail _ hmem, cover⟩
    · cases bs with
      | nil => simp at gap
      | cons front rest =>
        obtain ⟨hfront,hrest⟩ := List.pairwise_cons.mp sep
        obtain ⟨hf,hl,hsupp⟩ := hb front (.head _)
        have ht := hle _ hf
        have ho := front.ordered
        have near : front.first ≤ t+2*L+1 := by
          by_contra! h
          apply gap
          intro b he
          rcases List.mem_cons.mp he with rfl | hx
          · exact h
          · have hh := hfront _ hx
            change front.last+2*L+1 < b.first at hh
            change t+2*L+1 < b.first; omega
        let merged : Band := ⟨t,front.last,ht.trans ho⟩
        refine ⟨merged :: rest, List.pairwise_cons.mpr ⟨hfront,hrest⟩, ?_, ?_⟩
        · intro b he
          rcases List.mem_cons.mp he with rfl | he
          · refine ⟨.head _, .tail _ hl, ?_⟩
            intro x hx
            obtain ⟨hxlo,hxhi⟩ := Finset.mem_Icc.mp hx
            change t-L ≤ x at hxlo
            change x ≤ front.last+L at hxhi
            by_cases h : x ≤ t+L
            · exact single (Finset.mem_Icc.mpr ⟨hxlo,h⟩)
            · exact hsupp (Finset.mem_Icc.mpr ⟨by omega,hxhi⟩)
          · obtain ⟨x,y,z⟩ := hb b (.tail _ he)
            exact ⟨.tail _ x,.tail _ y,z⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨merged, .head _, le_rfl, ht.trans ho⟩
          · obtain ⟨b, hm, h1, h2⟩ := hc x hx
            rcases List.mem_cons.mp hm with rfl | hm
            · exact ⟨merged, .head _, ht.trans h1, h2⟩
            · exact ⟨b, .tail _ hm, h1, h2⟩

end Round4.PeriodicRepair
