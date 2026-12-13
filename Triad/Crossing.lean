import Triad.Chronological
import Triad.Replay

/-! The last comparison of two runs. The order hypotheses concern the
site after the physical section has been identified. Even within that
section a legal rotation need not be the chosen one. -/
namespace Barrier
open Triad
noncomputable section

structure Section (s t : ℕ) where
  mobile : Tag s
  tape : Path s t
  enabled : Mask s

abbrev Bank (s t : ℕ) := ℕ → Section s t
variable {s t g a k h H : ℕ} {i j l : Slot s t} {X Y : Bank s t}

def Section.out (b : Section s t) := outgoing b.enabled b.tape b.mobile
def Section.back (b : Section s t) := incoming b.enabled b.tape b.mobile

structure Departs (X : Bank s t) (g k : ℕ) (j : Slot s t) : Prop where
  lo : g ≤ k
  pick : (X k).out j
  fail : ∀ r, g ≤ r → r < k → ¬ ∃ u, (X r).out u

structure Arrives (Y : Bank s t) (g h : ℕ) (l : Slot s t) : Prop where
  lo : g ≤ h
  pick : (Y h).back l
  fail : ∀ r, g ≤ r → r < h → ¬ ∃ u, (Y r).back u

structure Transfer (X Y : Bank s t) (g a : ℕ) (i : Slot s t) : Prop where
  past : ∀ k, g ≤ k → k < a → ((∃ u, (X k).out u) ↔ ∃ u, (Y k).back u)
  edge : Jump (X a).tape (X a).mobile (Y a).tape (Y a).mobile i
  masks : ∀ d, d ≤ i.1 → ((X a).enabled d ↔ (Y a).enabled d)

def NoLater (k : ℕ) (j : Slot s t) (a : ℕ) (i : Slot s t) :=
  k < a ∨ (k = a ∧ (j = i ∨ Earlier j i))

def Later (h : ℕ) (l : Slot s t) (a : ℕ) (i : Slot s t) :=
  a < h ∨ (a = h ∧ Earlier i l)

theorem inverse_at (tr : Transfer X Y g a i) (out : Departs X g a i) :
    Arrives Y g a i := by
  refine ⟨out.lo,(inverse_choice tr.edge tr.masks).mp out.pick,?_⟩
  intro r gr ra
  exact fun e => out.fail r gr ra ((tr.past _ gr ra).mpr e)

theorem forward_at (tr : Transfer X Y g a i) (back : Arrives Y g a i) :
    Departs X g a i := by
  refine ⟨back.lo,(inverse_choice tr.edge tr.masks).mpr back.pick,?_⟩
  intro r gr ra
  exact fun e => back.fail r gr ra ((tr.past _ gr ra).mp e)

theorem earlier_irrefl : ¬Earlier i i := by
  rintro (x|⟨_,x⟩) <;> exact lt_irrefl _ x

theorem earlier_asymm (f : Earlier i j) (b : Earlier j i) : False := by
  rcases f with u|⟨u,v⟩ <;> rcases b with a|⟨a,c⟩ <;> omega

theorem no_cross (tr : Transfer X Y g a i) (out : Departs X g k j)
    (back : Arrives Y g h l) (before : NoLater k j a i) (after : Later h l a i) : False := by
  have ah : a ≤ h := by unfold Later at after; omega
  rcases before with early | ⟨rfl,earlier⟩
  · have f := out.pick
    exact back.fail k out.lo (by omega) ((tr.past _ out.lo early).mp ⟨_,f⟩)
  have goal : ∃ u, (Y k).back u ∧ (u = i ∨ Earlier u i) := by
    rcases earlier with rfl|e
    · exact ⟨_,(inverse_at tr out).pick,Or.inl rfl⟩
    obtain ⟨v,m,o⟩ := chronological tr.edge tr.masks out.pick e
    exact ⟨v,m,Or.inr o⟩
  obtain ⟨u,p,q⟩ := goal
  rcases after with f|⟨rfl,r⟩
  · exact back.fail _ out.lo f ⟨u,p⟩
  have eq : u = l := incoming.unique p back.pick
  subst u
  rcases q with rfl | q
  · exact earlier_irrefl r
  exact earlier_asymm q r

/-- Full detector plus ordered masked matching. The final two hypotheses
expose separately what is required of the circular intervals and of the
marker reconstruction. They apply only at heights which pass detection. -/
theorem exclude_crossing {g₀ h₀ k₀ : ℕ} {x₀ y₀ z₀ x y z : Grades}
    {mx my mz : Mass} {L M : Answers} {R : Message}
    (p : Arrival y₀ x₀ g₀ h₀ H) (p' : Arrival y₀ z₀ g₀ k₀ H)
    (same : R + prediction x₀ g₀ H L = R + prediction z₀ g₀ H M)
    (lx : L (barrier y₀ g₀ H) = tests x mx g H)
    (lz : M (barrier y₀ g₀ H) = tests z mz g H)
    (act : Arrival y x g h H) (alt : Edit y z a)
    (cx : MassEdit my mx h) (cz : MassEdit my mz a)
    (out : Departs X g k j) (back : Arrives Y g h l)
    (positions : g ≤ a → a ≤ barrier y g H → NoLater k j a i ∧ Later h l a i)
    (marker : g ≤ a → a ≤ h →
      (∀ N, prediction x g H N = prediction z g H N) → Transfer X Y g a i) :
    False := by
  obtain ⟨⟨lo,hi⟩,agree⟩ := exclude p p' same lx lz act alt cx cz
  obtain ⟨left,right⟩ := positions lo hi
  have u : a ≤ h := by unfold Later at right; omega
  exact no_cross (marker lo u (agree u)) out back left right

end
end Barrier
