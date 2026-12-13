import Triad.Gauges

/-! The only probabilistic inputs at a track are now the raw tests.
The display counts are independent of all gap data. -/
namespace Barrier.Lift
noncomputable section
open Gap Finset
open scoped Classical

structure Press (α : Type) (g k : ℕ) (Z V : Type) where
  test : Gauge α g
  edition : Edition α g k Z
  free : Finset V
  stable : test.Stable
  upper : ∀ u, edition.UpperCodes u free
  lower : ∀ M u, Local.simple edition.rule u → test.cap u.W M 9 →
    edition.LowerCodes M u (test.green u.W M) free
  extend : ∀ z M C, (edition.pilot z).path M C → test.cap C.t.W M 8 →
    (edition.pilot z).initial M C.t

namespace Press
variable {α V Z : Type} {g k : ℕ} (P : Press α g k Z V) {W : Gaps α g} {L M : Mask g}
  {δ C : ℝ} {A : ℕ}

def deal := P.edition.play.deal

def typical (W : Gaps α g) (L : Mask g) :=
  P.test.healthy W L ∧ P.edition.rule.lab.size≤2*((isolated W).card:ℤ)

def low (δ : ℝ) := 2*δ*P.edition.deck.card≤(P.test.leaves.card:ℝ)*P.free.card
def high (C : ℝ) := (k:ℝ)*P.free.card≤C*P.edition.deck.card

theorem start (p : P.high C) (h : (A:ℤ)≤P.edition.rule.lab.size) (u : Local α g) :
    (k:ℝ)*A*P.deal.initial u≤C :=
  P.edition.play.start (P.edition.cheap (P.upper u) p) h

theorem robust (p : P.test.healthy W L) : P.deal.robust W L := by
  intro r b u j off m
  obtain ⟨M,C,e,t,d,stop⟩ := (P.edition.valid b.2).resume (z:=ticket r b.1) m
  subst u
  exact stop (P.extend _ _ _ e (P.stable.repair p off t))

theorem ample (p : P.test.healthy W L) (z : P.low δ)
    (n : (P.edition.rule.order.flatMap W).Nodup) : P.edition.play.Ample W L δ := by
  intro i x e M l
  let u : Local α g := ⟨emptyAt W i,x⟩
  have h : u.simple P.edition.rule := (local_deletion (single_delete e)).nodup_iff.mp n
  have y := P.stable.single p e l
  refine P.edition.ample (P.lower M u h y.1) ?_
  have t : (P.test.leaves.card:ℝ)≤2*(P.test.green u.W M).card := by exact_mod_cast y.2
  unfold low at z
  linarith only [z,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) P.free.card)]

theorem ready (p : P.typical W L) (z : P.low δ) (d : 0≤δ)
    (n : ∀ j, (W j).Nodup) (u : ∀ j l x, x∈W j → x∈W l → j=l) :
    P.deal.ready W L (1-δ/1536) :=
  ⟨P.edition.play.fair (P.ample p.1 z (joined_simple P.edition.rule.once n u)) d u p.2,
    P.robust p.1⟩

end Press
end
end Barrier.Lift

