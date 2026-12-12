import Crest.Signal
import Crest.Line

/-! Each choice of foreign stationary guards gives just one short list
of possible colors, independent of the time and the shared mobile slot. -/
namespace Crest
open Finset Radius Round4.Catalogue Round4.RendererRanks Round4.GuardSampling Round4.AffineBlocks
variable {M d r h T : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

noncomputable def swatches (r : ℕ) [NeZero r] (y : Fin (d+2) → Fin M) (q : Shape (d+1) M) :=
  let c : ZMod r := center y q
  let S := signedBox r (reach r+28)
  (S.image (fun z => c-z)) ∪ (S.image (fun z => z-c))

theorem swatches_card (hr : 4096≤r) [NeZero r] (y : Fin (d+2) → Fin M) (q : Shape (d+1) M) :
    (swatches r y q).card ≤ 2^11 * root r * bits r := by
  have cap := signedBox_card (M:=r) (reach r+28)
  have one := (root_bounds (by omega : 1≤r)).1
  have two : 1≤bits r := Nat.succ_pos _
  have three : 1≤root r * bits r := Nat.mul_pos one two
  apply (card_union_le ..).trans
  exact (Nat.add_le_add (card_image_le.trans cap) (card_image_le.trans cap)).trans
    (by unfold reach; linarith only [three])

theorem contains [NeZero r] {y : Fin (d+2) → Fin M} {q : Shape (d+1) M} {v : ZMod r}
    (close : Near (reach r+28) (center y q:ZMod r) v) :
    v∈swatches r y q := by
  obtain ⟨w,h,eq⟩ := close
  have small := mem_signedBox (M:=r) _ _ h
  rcases eq with e|e
  · exact mem_union_left _ (mem_image.mpr ⟨_,small,by rw [e]; abel⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,small,by rw [e]; abel⟩)

variable {α K : Type} [DecidableEq α] [Field K] [Fintype K] [DecidableEq K]
variable {x : Fin (d+3) ≃ Option K} {a : Line K}

theorem erase (F G : Frame α d M) (j : Option (Fin (d+2))) (eq : F.label j=G.label none)
    (y : Fin (d+2) → Fin M) (ρ : Equiv.Perm (Fin (d+2))) (label : ∀ i, F.bg (y i)=G.res (ρ i)) :
    ∃ keep : α → Bool, (∀ i, keep (G.bg i)=true) ∧ (∀ i, keep (G.label i)=false) ∧
      (∀ s, keep (F.bg s)=true ↔ s∉univ.image y) ∧ (∀ i, keep (F.res i)=true ↔ some i≠j) := by
  classical
  let keep (z : α) := decide (∀ k, G.label k≠z)
  have old (i) : keep (G.bg i)=true := decide_eq_true_iff.mpr (fun k => G.separate k i)
  have active (i) : keep (G.label i)=false := decide_eq_false_iff_not.mpr (fun inv => inv i rfl)
  have cut (s) : keep (F.bg s)=true ↔ s∉univ.image y := by
    rw [show keep (F.bg s)=true ↔ ∀ k, G.label k≠F.bg s from decide_eq_true_iff]
    constructor
    · intro all has; obtain ⟨u,_,rfl⟩ := mem_image.mp has
      exact all (some (ρ u)) (label u).symm
    · intro out k e
      cases k with
      | none => exact F.separate j s (eq.trans e)
      | some l =>
        obtain ⟨i,rfl⟩ := ρ.surjective l
        exact out (mem_image.mpr ⟨i,mem_univ _,F.bg.injective ((label i).trans e)⟩)
  have res (i) : keep (F.res i)=true ↔ some i≠j := by
    rw [show keep (F.res i)=true ↔ ∀ k, G.label k≠F.res i from decide_eq_true_iff]
    constructor
    · intro all ij; subst j; exact all none eq.symm
    · intro ne k e
      cases k with
      | none => exact ne (F.label.injective (e.symm.trans eq.symm))
      | some l =>
        obtain ⟨u,rfl⟩ := ρ.surjective l
        exact F.separate (some i) (y u) (e.symm.trans (label u).symm)
  exact ⟨keep,old,active,cut,res⟩

theorem private_labels (F G : Frame α d M) (b : Neighbour x a) (w : Guards x a ↪ Sites M)
    (embed : Point (d+3) K ↪ α) (roles : Option (Fin (d+2)) ≃ Fin (d+3))
    (guards : ∀ p, F.bg (site w p)=embed p.val)
    (labels : ∀ j, G.label j=embed (point x b.val (roles j))) (same : roles none=sharedIndex b) :
    ∃ ρ : Equiv.Perm (Fin (d+2)), ∀ i, F.bg (positions ((privateGuards b).trans w) i)=G.res (ρ i) := by
  let e := roles.trans (finSuccEquiv' (sharedIndex b))
  have mob : e none=none := by simp [e,same]
  refine ⟨(Equiv.removeNone e).symm,?_⟩
  intro i
  obtain ⟨l,rfl⟩ := (Equiv.removeNone e).surjective i
  rw [Equiv.symm_apply_apply]
  have role : e (some l)=some (Equiv.removeNone e l) := by
    cases h : e (some l) with
    | none => exact False.elim (Option.some_ne_none l (e.injective (h.trans mob.symm)))
    | some u => exact ((Equiv.removeNone_some e ⟨u,h⟩).trans h).symm
  have idx := finSuccEquiv'_eq_some.mp role
  change F.bg (site w (privateGuards b (Equiv.removeNone e l)))=G.label (some l)
  rw [guards,labels]
  change embed (point x b.val ((sharedIndex b).succAbove (Equiv.removeNone e l)))=_
  rw [idx]


set_option maxHeartbeats 1200000 in
theorem explain [NeZero r] (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M)
    (w : Guards x a ↪ Sites M) (cat : Neighbour x a → Finset (Shape (d+1) M))
    (ev : Even (d+2)) (div : r ∣ M) (gp : 0<h-1)
    (good : ∀ b : Neighbour x a, Steady r q (positions ((privateGuards b).trans w)))
    (few : ∀ (b : Neighbour x a) t, (nearPairs T (placed q t) (fun l => site w (privateGuards b l))).card≤10)
    (hit : Conflict embed q r h w cat) :
    ∃ b : Neighbour x a, LineHit b embed r h w ∧ ∃ v∈cat b,
      tint r v ∈ swatches r (positions ((privateGuards b).trans w)) q := by
  obtain ⟨b,F,G,roles,rf,rg,bf,bg,anchor,collision,guards,labels,same,rfl,sweep,mem,j,common⟩ := hit
  refine ⟨b,⟨F,G,roles,rf,rg,bf,bg,anchor,collision,guards,labels,same⟩,G.shape,mem,?_⟩
  let y := positions ((privateGuards b).trans w)
  have inj := positions_inj ((privateGuards b).trans w)
  obtain ⟨ρ,label⟩ := private_labels F G b w embed roles guards labels same
  obtain ⟨keep,old,active,background,resident⟩ := erase F G j common y ρ label
  obtain ⟨order,close⟩ := read_static F G rf rg keep old active collision sweep y j ρ label inj background resident gp ev div
  exact contains (measured y F.shape inj ev (good b) F.shift F.phase j (few b F.shift) order _ close)

end Crest

