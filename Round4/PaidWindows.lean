import Round4.FlagIntervals
import Round4.PhysicalFlags

/-! Turn the union of padded physical times into a budget for the repairs.
Coordinates in a Window are local; CoversFlag records their absolute time
and preserves the label of the flag. -/

namespace Round4.PeriodicRepair

abbrev Flag := Option Nat × Nat
abbrev TimedFlags := Finset (Nat × Flag)

def labelsIn (events : TimedFlags) (b : Band) : Finset Flag :=
  (events.filter (fun e => b.first ≤ e.1 ∧ e.1 ≤ b.last)).image Prod.snd

def CoversFlag {k H : Nat} (cursor : Nat) : List (Window k H) → Nat → Flag → Prop
  | [], _, _ => False
  | w :: ws, t, f =>
    (cursor + w.first ≤ t ∧ t ≤ cursor + w.last ∧ f ∈ w.bad) ∨
    CoversFlag (cursor + w.width) ws t f

/-- Debit each whole padded band once. The padding paid for one band
is removed before processing the later bands. -/
theorem windows_from_bands {k H M : Nat} (events : TimedFlags) (bs : List Band)
    (cursor : Nat) (paid : Finset Nat) (room : cursor + 2*(k+1) ≤ M)
    (sep : bs.Pairwise (Band.separated (H+2)))
    (leading : ∀ b ∈ bs, cursor + H ≤ b.first)
    (trailing : ∀ b ∈ bs, b.last + 3 + 2*(k+1) ≤ M)
    (funded : ∀ b ∈ bs, b.pad (H+2) ⊆ paid)
    (sparse : ∀ b ∈ bs, 2*(labelsIn events b).card < H)
    (roles : ∀ e ∈ events, PositiveParking.roleIndex e.2.1 ≤ k) :
    ∃ ws : List (Window k H),
      cursor + totalWidth ws + 2*(k+1) ≤ M ∧ flagBudget ws ≤ paid.card ∧
      ∀ b ∈ bs, ∀ e ∈ events, b.contains e.1 → CoversFlag cursor ws e.1 e.2 := by
  classical
  induction bs generalizing cursor paid with
  | nil => exact ⟨[], by simpa [totalWidth] using room, by simp [flagBudget], by simp⟩
  | cons b bs ih =>
    obtain ⟨hsep,htail⟩ := List.pairwise_cons.mp sep
    have hbefore := leading b (.head _)
    have hafter := trailing b (.head _)
    have ho := b.ordered
    let w : Window k H := {
      width := b.last + 3 - cursor
      first := b.first - cursor
      last := b.last - cursor
      bad := (labelsIn events b).toList
      ordered := by omega
      leftRoom := by omega
      rightRoom := by omega
      sparse := by simpa using sparse b (.head _)
      roles := by
        intro f hf
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hf)
        exact roles _ (Finset.mem_filter.mp he).1 }
    have advance : cursor + w.width = b.last + 3 := by dsimp [w]; omega
    have hfund := funded b (.head _)
    obtain ⟨ws, hroom, hcost, hcovered⟩ := ih (b.last+3) (paid \ b.pad (H+2)) hafter htail
      (fun c hc => by have hs := hsep c hc; unfold Band.separated at hs; omega)
      (fun c hc => trailing c (.tail _ hc))
      (fun c hc x hx => by
        have hs := hsep c hc
        change b.last+2*(H+2)+1 < c.first at hs
        refine Finset.mem_sdiff.mpr ⟨funded c (.tail _ hc) hx, ?_⟩
        have hxlo := (Finset.mem_Icc.mp hx).1
        intro hh
        have hxhi := (Finset.mem_Icc.mp hh).2
        omega)
      (fun c hc => sparse c (.tail _ hc))
    refine ⟨w :: ws, ?_, ?_, ?_⟩
    · change cursor + (w.width + totalWidth ws) + 2*(k+1) ≤ M; omega
    · change (w.last - w.first + H + 2) + flagBudget ws ≤ paid.card
      have hpaidSize := Finset.card_le_card hfund
      have hpaid : w.last - w.first + H + 2 ≤ (b.pad (H+2)).card := by
        simp only [Band.pad, Nat.card_Icc]; dsimp [w]; omega
      rw [Finset.card_sdiff_of_subset hfund] at hcost
      omega
    · intro c hc e he hct
      rcases List.mem_cons.mp hc with rfl | hc
      · left
        obtain ⟨h1,h2⟩ := hct
        refine ⟨by dsimp [w]; omega, by dsimp [w]; omega, Finset.mem_toList.mpr ?_⟩
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he,h1,h2⟩, rfl⟩
      · right; rw [advance]; exact hcovered c hc e he hct

end Round4.PeriodicRepair
