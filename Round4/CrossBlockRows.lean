import Round4.StationaryFlags
import Crest.Line

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardSampling Round4.GuardPatterns Round4.RendererRanks
variable {K α : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K}

/-- Any common row of two different surviving blocks gives an actual flag
occupied by the shared name. Applying the repair's occupancy exclusion
to this slot separates every row in the two realized traces. -/
theorem cross_block_flag {a b : Line K} (different : a≠b) (embed : Point (d+3) K ↪ α)
    (F G : Frame α d M) (rawF : RawGeometry r h F.shape) (rawG : RawGeometry r h G.shape)
    (balF : BalancedShape r F.shape) (balG : BalancedShape r G.shape)
    (w : Guards x a ↪ Sites M) (v : Guards x b ↪ Sites M)
    (R S : Option (Fin (d+2)) ≃ Fin (d+3))
    (guardsF : ∀ p, F.bg (site w p)=embed p.val) (guardsG : ∀ p, G.bg (site v p)=embed p.val)
    (labelsF : ∀ z, F.label z=embed (point x a (R z))) (labelsG : ∀ z, G.label z=embed (point x b (S z)))
    (anchor : F.bg 0=G.bg 0) (equal : F.literal.IsRotated G.literal) (sweep : SweepMask G.phase)
    (back : SweepMask F.phase) (cat : Line K → Finset (Shape (d+1) M))
    (survF : ¬Crest.Conflict embed F.shape r h w (fun b => cat b.val))
    (survG : ¬Crest.Conflict embed G.shape r h v (fun a => cat a.val))
    (current : F.shape∈cat a) (selected : G.shape∈cat b)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) :
    ∃ (nb : Neighbour x a) (j : Fin (d+2)), nb.val=b ∧
      F.res j=embed (point x nb.val (sharedIndex nb)) ∧
      (F.shift,(role nb,slot j))∈stationaryFlags embed F.shape r h role slot w (fun z => cat z.val) := by
  classical
  have one : ∃ i : Fin (d+2), point x b (S (some i))∈block x a := by
    by_contra! all
    let n : Neighbour x a := ⟨b,different.symm,meeting x b a⟩
    have here : point x b (sharedIndex n)∈block x a := n.property.2.choose_spec
    have eq : S none=sharedIndex n := by
      obtain ⟨j,hj⟩ := S.surjective (sharedIndex n)
      cases j with
      | none => exact hj
      | some j => exact False.elim (all j (by rw [hj]; exact here))
    obtain ⟨i,_,e⟩ := mem_map.mp here
    refine survF ⟨n,F,G,S,rawF,rawG,balF,balG,anchor,equal,guardsF,labelsG,eq,rfl,sweep,selected,R.symm i,?_⟩
    rw [labelsF,labelsG,Equiv.apply_symm_apply,eq]
    exact congrArg embed e
  have two : ∃ j : Fin (d+2), point x a (R (some j))∈block x b := by
    by_contra! all
    let n : Neighbour x b := ⟨a,different,meeting x a b⟩
    have here : point x a (sharedIndex n)∈block x b := n.property.2.choose_spec
    have eq : R none=sharedIndex n := by
      obtain ⟨j,hj⟩ := R.surjective (sharedIndex n)
      cases j with
      | none => exact hj
      | some j => exact False.elim (all j (by rw [hj]; exact here))
    obtain ⟨i,_,e⟩ := mem_map.mp here
    refine survG ⟨n,G,F,R,rawG,rawF,balG,balF,anchor.symm,equal.symm,guardsG,labelsF,eq,rfl,back,current,S.symm i,?_⟩
    rw [labelsG,labelsF,Equiv.apply_symm_apply,eq]
    exact congrArg embed e
  obtain ⟨i,hi⟩ := one; obtain ⟨j,hj⟩ := two
  let nb : Neighbour x a := ⟨b,different.symm,S (some i),hi⟩
  have own (line : Line K) (idx) : point x line idx∈block x line := mem_map.mpr ⟨idx,mem_univ _,rfl⟩
  have unique := card_le_one.mp (overlap x a b different)
  have common := unique _ (mem_inter.mpr ⟨own a _,hj⟩) _ (mem_inter.mpr ⟨hi,own b _⟩)
  have hs : point x b (sharedIndex nb)∈block x a := nb.property.2.choose_spec
  have idx : S (some i)=sharedIndex nb := (point x b).injective
    (unique _ (mem_inter.mpr ⟨hi,own b _⟩) _ (mem_inter.mpr ⟨hs,own b _⟩))
  have same : F.res j=G.res i := (labelsF _).trans ((congrArg embed common).trans (labelsG _).symm)
  refine ⟨nb,j,rfl,same.trans ((labelsG _).trans (congrArg (fun t => embed (point x b t)) idx)),?_⟩
  let names := S.trans (finSuccEquiv' (sharedIndex nb))
  have sn : names (some i)=none := by simp [names,idx]
  obtain ⟨u,hu⟩ : ∃ u, names none=some u := by
    cases e : names none with
    | none => exact False.elim (Option.some_ne_none i (names.injective (sn.trans e.symm)))
    | some u => exact ⟨u,rfl⟩
  let c : Choice (Fin (d+2)) := ⟨u,names (some 0),fun eq => Option.some_ne_none 0 (names.injective (eq.trans hu.symm))⟩
  apply (mem_stationaryFlags ..).mpr
  exact ⟨nb,j,c,rfl,⟨⟨F,G,S,i,rfl,rfl,rawF,rawG,balF,balG,anchor,equal,same,idx,
    guardsF,labelsG,hu,rfl,sweep,selected⟩⟩⟩

end Round4.AffineBlocks
