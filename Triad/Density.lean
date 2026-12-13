import Triad.Pilot

/-! Finite register-count interface. Z is the space of additive
constants, V the space of free variables at a boundary, and Λ the
set of leaf addresses. Only the finite sets in use are counted. -/
namespace Barrier.Lift
noncomputable section
open Gap Circle Finset
open scoped Classical
variable {α : Type} {g k : ℕ} {Q : Rule α (Fin g)} {u v : Local α g} {a b j : Fin g}
  {C H : Course (Local α g) g} {L : Trace (Local α g) g} {M : Mask g}

structure Edition (α : Type) (g k : ℕ) (Z : Type) where
  rule : Rule α (Fin g)
  size : 1≤rule.lab.size
  deck : Finset Z
  room : deck.Nonempty
  pilot : Z → Pilot α g
  valid : ∀ z, (pilot z).Valid rule k

namespace Edition
variable {Z V Λ : Type} (E : Edition α g k Z)

def play : Played α g k Z where
  rule := E.rule
  size := E.size
  constants := Lottery.uniform E.deck E.room
  guides r b z := (E.pilot z).restrict E.rule (ticket r b)
  common _ _ _ := rfl
  goal _ _ _ := rfl
  ok _ _ z := (E.valid z).ok _

def starts (u : Local α g) := E.deck.filter (fun z => ∃ M, (E.pilot z).initial M u)
def choices (M : Mask g) (u : Local α g) := E.deck.filter (fun z => (E.pilot z).has M u)

variable {δ c : ℝ} {T : Finset V} {S : Finset Λ}

def UpperCodes (u : Local α g) (T : Finset V) :=
  ∃ f : V → Z, ∀ z∈E.deck, ∀ M, (E.pilot z).initial M u → ∃ v∈T, f v=z

def LowerCodes (M : Mask g) (u : Local α g) (S : Finset Λ) (T : Finset V) :=
  ∃ f : Λ × V → Z, Set.InjOn f ↑(S ×ˢ T) ∧
    ∀ l∈S, ∀ v∈T, f (l,v)∈E.deck ∧ (E.pilot (f (l,v))).has M u

theorem start_bound (d : E.UpperCodes u T) : (E.starts u).card≤T.card := by
  obtain ⟨f,t⟩ := d
  apply le_trans _ (card_image_le (f:=f))
  apply card_le_card
  intro z h
  obtain ⟨e,M,m⟩ := mem_filter.mp h
  exact mem_image.mpr (t _ e _ m)

theorem choice_bound (d : E.LowerCodes M u S T) : S.card*T.card≤(E.choices M u).card := by
  obtain ⟨f,w,t⟩ := d
  rw [←card_product]
  refine card_le_card_of_injOn f ?_ w
  rintro ⟨l,v⟩ e
  obtain ⟨p,r⟩ := mem_product.mp e
  exact mem_filter.mpr (t l p v r)

theorem nonempty : (0:ℝ)<E.deck.card := by exact_mod_cast card_pos.mpr E.room

theorem cheap (d : E.UpperCodes u T) (w : (k:ℝ)*T.card≤c*E.deck.card) : E.play.Cheap u c := by
  intro b
  let p := E.play.residue u
  have v : ∀ z, (E.play.guides p b z).launch u → ∃ M, (E.pilot z).initial M u := by
    rintro z ⟨M,C,⟨r,_⟩,s⟩
    exact ⟨M,C,r,s⟩
  refine le_trans (mul_le_mul_of_nonneg_left ((Lottery.uniform E.deck E.room).prob_mono v)
    (by positivity)) ?_
  rw [Lottery.uniform_prob,← mul_div_assoc,div_le_iff₀ E.nonempty]
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast E.start_bound d) (by positivity)) w

theorem ample (d : E.LowerCodes M u S T) (w : δ*E.deck.card≤(S.card:ℝ)*T.card) :
    δ≤E.play.constants.prob (fun z => (E.play.on u z).select M u) := by
  have e (z : Z) (m : (E.pilot z).has M u) : (E.play.on u z).select M u :=
    (E.valid z).select m
  refine le_trans ?_ ((Lottery.uniform E.deck E.room).prob_mono e)
  rw [Lottery.uniform_prob,le_div_iff₀ E.nonempty]
  exact w.trans (by exact_mod_cast E.choice_bound d)

end Edition
end
end Barrier.Lift

