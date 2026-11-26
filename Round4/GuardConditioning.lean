import Round4.GuardSampling

namespace Round4.GuardSampling
open Finset
variable {M s : Nat} [NeZero M] {O : Type} [Fintype O]
attribute [local instance 10] Classical.propDecidable

/-- Outside guards already occupy distinct sites in U. -/
def available (U : Finset (ZMod M)) (y : O ↪ U) : Finset (ZMod M) :=
  U \ univ.image (fun i => (y i).val)

omit [NeZero M] in
theorem available_card (U : Finset (ZMod M)) (y : O ↪ U) :
    (available U y).card = U.card-Fintype.card O := by
  have inj : Function.Injective (fun i => (y i).val) := Subtype.val_injective.comp y.injective
  rw [available,card_sdiff_of_subset (by intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact (y i).property),
    card_image_of_injective _ inj,card_univ]

/-- Splitting off the conditioned guards is a bijection of the original
uniform injection space. Every fiber is the full set of private injections
into the sites still available. -/
def splitGuards (U : Finset (ZMod M)) (O I : Type) [Fintype O] :
    ((O ⊕ I) ↪ U) ≃ Σ y : O ↪ U, I ↪ available U y where
  toFun w :=
    let y : O ↪ U := ⟨fun i => w (.inl i),w.injective.comp Sum.inl_injective⟩
    ⟨y,⟨fun i => ⟨(w (.inr i)).val,mem_sdiff.mpr ⟨(w (.inr i)).property,by
      rintro mem; obtain ⟨j,_,eq⟩ := mem_image.mp mem
      exact Sum.inl_ne_inr (w.injective (Subtype.ext eq))⟩⟩,
      fun a b eq => Sum.inr_injective (w.injective (Subtype.ext (congrArg (fun v : available U y => v.val) eq)))⟩⟩
  invFun p :=
    let y := p.1
    let z := p.2
    let v (i : I) : U := ⟨(z i).val,(mem_sdiff.mp (z i).property).1⟩
    let w := Sum.elim y v
    ⟨w,by
      intro a b eq
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (y.injective eq)
        | inr b => exact False.elim ((mem_sdiff.mp (z b).property).2
            (mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val eq⟩))
      | inr a =>
        cases b with
        | inl b => exact False.elim ((mem_sdiff.mp (z a).property).2
            (mem_image.mpr ⟨b,mem_univ _,congrArg Subtype.val eq.symm⟩))
        | inr b => exact congrArg Sum.inr (z.injective (Subtype.ext (congrArg (fun v : U => v.val) eq)))⟩
  left_inv w := by ext i; cases i <;> rfl
  right_inv p := by rcases p with ⟨y,z⟩; rfl

noncomputable def precedingArc (v : ZMod M) (t : Nat) : Finset (ZMod M) :=
  (range t).image fun j => v-((j+1:Nat):ZMod M)

omit [NeZero M] in
theorem preceding_arc_card (v : ZMod M) (t : Nat) (fit : t≤M) : (precedingArc v t).card=t := by
  rw [precedingArc,card_image_of_injOn,card_range]
  intro i hi j hj eq
  have h : (i:ZMod M) = j := by simpa using eq
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le fit),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le fit)] using hv

/-- Lower bound on the number of available guard sites in a true circular
arc after excluding all conditioned guards and the old anchor. -/
theorem available_in_arc (y : O ↪ (univ.erase (0:ZMod M))) (v : ZMod M) (t : Nat) (fit : t≤M) :
    t-(Fintype.card O+1) ≤ (available (univ.erase 0) y ∩ precedingArc v t).card := by
  let A := available (univ.erase 0) y
  let C := precedingArc v t
  have parts := card_sdiff_add_card_inter C A
  have out : C\A ⊆ Aᶜ := by intro z hz; exact mem_compl.mpr (mem_sdiff.mp hz).2
  have cap := card_le_card out
  rw [card_compl] at cap
  have ca : C.card=t := preceding_arc_card v t fit
  have aa : A.card=M-1-Fintype.card O := by
    dsimp only [A]; rw [available_card,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [ZMod.card] at cap
  change _ ≤ (A∩C).card
  rw [inter_comm]; omega

end Round4.GuardSampling
