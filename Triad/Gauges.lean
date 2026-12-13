import Triad.Density
import Triad.Sweep

/-! Grade tests applied before sampling the additive constants.
The leaf lower bound only uses a finite family of addresses. -/
namespace Barrier.Lift
noncomputable section
open Gap Timeline Timeline.Job Finset
open scoped Classical

abbrev Branch := ℕ → ℕ

structure Gauge (α : Type) (g : ℕ) where
  K : Arity
  c : Tail.Config
  leaves : Finset Branch
  grade : Gaps α g → Mask g → Box → ℕ

namespace Gauge
variable {α : Type} {g : ℕ} (G : Gauge α g) {W V : Gaps α g} {M L : Mask g}
  {x : α} {j : Fin g}

def cap (W : Gaps α g) (L : Mask g) (r : ℕ) :=
  ∀ z, Rig.topBoxes G.K G.c z → r≤G.grade W L z

def green (W : Gaps α g) (L : Mask g) :=
  G.leaves.filter (GoodLeaf G.K G.c.H (G.grade W L))

def healthy (W : Gaps α g) (L : Mask g) :=
  G.cap W L 9 ∧ G.leaves.card≤2*(G.green W L).card

structure Stable : Prop where
  close : ∀ W V j, (∀ i, i≠j → V i=W i) → ∀ L M, M≤L → ∀ z, G.grade W L z≤G.grade V M z+1
  delete : ∀ W j x, W j=[x] → ∀ L M, M≤L → ∀ z, G.grade W L z≤G.grade (emptyAt W j) M z

variable {G}
theorem green_mono (u : ∀ z, G.grade W L z≤G.grade V M z) :
    G.green W L ⊆ G.green V M := by
  intro l h
  obtain ⟨e,p,a⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨e,p,?_⟩
  intro i s t b k r m
  exact (a i s t b k r m).trans (u _)

theorem healthy.mono (h : G.healthy W L) (u : ∀ z, G.grade W L z≤G.grade V M z) :
    G.healthy V M := by
  exact ⟨fun z t => (h.1 z t).trans (u _),h.2.trans (Nat.mul_le_mul_left _ (card_le_card (green_mono u)))⟩

theorem Stable.single (h : G.Stable) (p : G.healthy W L) (q : W j=[x]) (m : M≤L) :
    G.healthy (emptyAt W j) M := p.mono (h.delete _ _ _ q _ _ m)

theorem Stable.repair (h : G.Stable) (p : G.healthy W L) (off : ∀ i, i≠j → V i=W i)
    (m : M≤L) : G.cap V M 8 := by
  intro z t
  have := (p.1 z t).trans (h.close _ _ _ off _ _ m _)
  omega

end Gauge
end
end Barrier.Lift

