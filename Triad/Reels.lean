import Triad.Projection

/-! Reduction to counts at virtual states before the affine shift.
Both register maps may be arbitrary functions. In particular the
initial display is independent of the mask. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Circle
open scoped Classical

namespace Studio
variable {α U Z : Type} {s t g k i j : ℕ} [AddCommGroup Z] [Module Digit Z]
  {f : Flags g} {a b x y : Fin g} {M : Mask g} {W V : Gaps α g}
  {c : Z} {u v : Local α g} {D E : ℕ → Local α g}
  {J K : Film α U Z g s t} {S : Studio α U Z g s t}
  {C H : Course (Local α g) g}

variable {X : Type} {G : Gauge α g}

def At (S : Studio α U Z g s t) (v : Local α g) (J : Film α U Z g s t) (i : ℕ) :=
  J.board i=S.P.data S.tag v (J.board i).light

structure Reels (S : Studio α U Z g s t) (G : Gauge α g) (k : ℕ) (X : Type) where
  cert : S.Cert k
  size : 1≤S.lab.size
  stable : G.Stable
  deck : Finset Z
  free : Finset X
  room : deck.Nonempty
  shift : ∀ W u, u∈deck → u-S.P.total S.inc S.tag W∈deck
  first : X → Z
  covers : ∀ f M J, S.allows f M J → ∃ x∈free, first x=J.screen 0
  resume : ∀ M (v : Local α g) J, S.eligible v.W M J → S.At v J J.size → G.cap v.W M 8 →
    ∃ K, S.eligible v.W M K ∧ S.At v K 0 ∧ K.screen 0=J.screen J.size
  leaves : ∀ M (v : Local α g), G.cap v.W M 9 →
    ∃ F : Branch × X → Z, Set.InjOn F ↑(G.green v.W M ×ˢ free) ∧
      ∀ l∈G.green v.W M, ∀ x∈free, F (l,x)∈deck ∧
        ∃ J i, S.eligible v.W M J ∧ i≤J.size ∧ S.At v J i ∧ J.screen i=F (l,x)

namespace Reels
variable (R : S.Reels G k X)
def edition : Edition α g k Z := ⟨S.rule,R.size,R.deck,R.room,S.play,R.cert.correct⟩

theorem upper (v : Local α g) : R.edition.UpperCodes v R.free := by
  refine ⟨fun x => R.first x-S.P.total S.inc S.tag v.W,?_⟩
  rintro c _ M ⟨_,⟨J,D,d,rfl⟩,rfl⟩
  obtain ⟨x,e,w⟩ := R.covers _ _ _ d.live
  refine ⟨x,e,?_⟩
  change R.first x-S.P.total S.inc S.tag (D 0).W=c
  rw [w,(d.cuts 0 (Nat.zero_le _)).display,add_sub_cancel_right]

theorem lower (n : v.simple S.rule) (h : G.cap v.W M 9) :
    R.edition.LowerCodes M v (G.green v.W M) R.free := by
  obtain ⟨F,e,r⟩ := R.leaves M v h
  refine ⟨fun a => F a-S.P.total S.inc S.tag v.W,?_,?_⟩
  · intro a u b w m
    exact e u w (sub_left_inj.mp m)
  intro l d x b
  obtain ⟨u,J,i,p,t,g,j⟩ := r l d x b
  refine ⟨R.shift _ _ u,R.cert.occurs p t ⟨⟨.refl ..,g⟩,n,?_⟩⟩
  rw [j,sub_add_cancel]

include R in
theorem extend (m : (S.play c).path M C) (w : G.cap C.t.W M 8) :
    (S.play c).initial M C.t := by
  obtain ⟨J,D,d,rfl⟩ := m
  have e := d.cuts _ le_rfl
  have p : S.eligible (D J.size).W M J := by
    unfold eligible;rw [←e.board.same.flags];exact d.live
  obtain ⟨K,a,b,t⟩ := R.resume _ _ _ p e.board.board w
  exact R.cert.launches a ⟨⟨.refl ..,b⟩,e.simple,t.trans e.display⟩

def press : Press α g k Z X where
  test := G
  edition := R.edition
  free := R.free
  stable := R.stable
  upper := R.upper
  lower _ _ := R.lower
  extend _ _ _ := R.extend

end Reels
end Studio
end
end Barrier.Lift

