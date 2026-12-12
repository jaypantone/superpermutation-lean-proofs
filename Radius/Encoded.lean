import Radius.Ranks

/-! The coordinate change for a specified set of private columns. -/
namespace Radius
open Finset Round4.Catalogue Round4.GuardPatterns Round4.GuardSampling Round4.AffineBlocks
open Round4.RendererRanks
variable {S : Type} [Fintype S] {d n M : ℕ} [NeZero M]

def fixedRows (col : Fin n → Fin (d+2)) : Finset (Fin (d+2)) := (univ.image col)ᶜ

def translated (q : Shape (d+1) M) (t : ZMod M) (names : Fin (d+2) ↪ S) (col : Fin n → Fin (d+2))
    (w : S ↪ Sites M) (s : S) : ZMod M :=
  placedRank q t (fixedRows col) ((fixedRows col).image fun j => Round4.AffineBlocks.site w (names j))
    (Round4.AffineBlocks.site w s)

omit [Fintype S] in
private theorem val_inj (w : S ↪ Sites M) : Function.Injective (Round4.AffineBlocks.site w) := by
  intro i j e
  apply w.injective; apply Subtype.ext; apply ZMod.val_injective M; exact congrArg Fin.val e

omit [Fintype S] in
private theorem consistent (names : Fin (d+2) ↪ S) (col : Fin n → Fin (d+2)) (w v : S ↪ Sites M)
    (same : ∀ s, s∉Set.range (fun j => names (col j)) → w s=v s) :
    (fixedRows col).image (fun j => Round4.AffineBlocks.site w (names j)) =
      (fixedRows col).image (fun j => Round4.AffineBlocks.site v (names j)) := by
  apply image_congr
  intro j hj
  have free : names j ∉ Set.range (fun i => names (col i)) := by
    rintro ⟨i,e⟩
    exact (mem_compl.mp hj) (mem_image.mpr ⟨i,mem_univ _,names.injective e⟩)
  exact Fin.ext (congrArg (fun z : Sites M => z.val.val) (same _ free))

theorem translated_fixed (q : Shape (d+1) M) (t : ZMod M) (names : Fin (d+2) ↪ S)
    (col : Fin n → Fin (d+2)) (w v : S ↪ Sites M)
    (same : ∀ s, s∉Set.range (fun j => names (col j)) → w s=v s)
    (s : S) (outside : s∉Set.range (fun j => names (col j))) :
    translated q t names col w s=translated q t names col v s := by
  have z : Round4.AffineBlocks.site w s=Round4.AffineBlocks.site v s :=
    Fin.ext (congrArg (fun z : Sites M => z.val.val) (same _ outside))
  unfold translated
  rw [consistent names col w v same,z]

theorem translated_recover (q : Shape (d+1) M) (t : ZMod M) (names : Fin (d+2) ↪ S)
    (col : Fin n → Fin (d+2)) (w v : S ↪ Sites M)
    (same : ∀ s, s∉Set.range (fun j => names (col j)) → w s=v s)
    (selected : ∀ j, translated q t names col w (names (col j))=translated q t names col v (names (col j))) :
    w=v := by
  have free (p : S ↪ Sites M) (i : Fin n) :
      Round4.AffineBlocks.site p (names (col i)) ∉ (fixedRows col).image (fun j => Round4.AffineBlocks.site p (names j)) := by
    intro hit
    obtain ⟨j,hj,e⟩ := mem_image.mp hit
    exact (mem_compl.mp hj) (mem_image.mpr ⟨i,mem_univ _,(names.injective (val_inj p e)).symm⟩)
  apply DFunLike.ext
  intro s
  by_cases h : s∈Set.range (fun j => names (col j))
  · obtain ⟨j,rfl⟩ := h
    have eq := selected j
    unfold translated at eq
    have left := free w j
    rw [consistent names col w v same] at eq left
    have recover := placed_inj q t (card_image_of_injective _ ((val_inj v).comp names.injective)) left (free v j) eq
    apply Subtype.ext; apply ZMod.val_injective M; exact congrArg Fin.val recover
  exact same _ h

private theorem sum_coordinates [DecidableEq S] (names : Fin (d+2) ↪ S)
    (c : Choice (Fin (d+2))) (y : S → ZMod M) :
    (∑ s, (globalEntry names (d+2) c s:ZMod M)*y s) =
      ∑ j, (entry (d+2) c j:ZMod M)*y (names j) := by
  have one (s : S) : (globalEntry names (d+2) c s:ZMod M)*y s =
      ∑ j, if names j=s then (entry (d+2) c j:ZMod M)*y s else 0 := by
    simp [globalEntry,sum_mul,ite_mul]
  simp_rw [one]
  rw [sum_comm]
  simp only [Finset.sum_ite_eq,mem_univ,ite_true]

theorem translated_sum [DecidableEq S] (q : Shape (d+1) M) (t : ZMod M) (names : Fin (d+2) ↪ S)
    (col : Fin n → Fin (d+2)) (w : S ↪ Sites M) (c : Choice (Fin (d+2))) (j : Fin (d+2)) :
    ∃ e : ℤ, |e| ≤ 2*((d:ℤ)+2)*(n+1) ∧
      referenceOffset q t j (fun u => Round4.AffineBlocks.site w (names u)) c =
        (∑ s, (globalEntry names (d+2) c s:ZMod M)*translated q t names col w s)+
          (timeCoeff (d+2) c:ZMod M)*(((q j).val:ZMod M)+t)+e := by
  let y := fun u => Round4.AffineBlocks.site w (names u)
  let U := fixedRows col
  let full u := reference q t j (univ.image y) (y u)
  let base u := placedRank q t U (U.image y) (y u)
  let err u := full u - base u
  have bound (u) : |err u| ≤ (n:ℤ)+1 := rank_close q t U y j (y u) (by
    simp only [U,fixedRows,compl_compl]; exact card_image_le.trans (by simp))
  let E := ∑ i, entry (d+2) c i*err i
  have small : |E| ≤ 2*((d:ℤ)+2)*(n+1) := by
    have mass := row_mass c (d+2) (by omega)
    simp only [Fintype.card_fin] at mass
    calc
      _ ≤ ∑ i, |entry (d+2) c i*err i| := abs_sum_le_sum_abs .. 
      _ ≤ ∑ i, |entry (d+2) c i| * ((n:ℤ)+1) := sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  refine ⟨E,small,?_⟩
  rw [sum_coordinates]
  have separate (i) : (full i:ZMod M)=(base i:ZMod M)+(err i:ZMod M) := by simp [err]
  change (timeCoeff (d+2) c:ZMod M)*_+∑ i, (entry (d+2) c i:ZMod M)*(full i:ZMod M) =
    (∑ i,(entry (d+2) c i:ZMod M)*(base i:ZMod M))+_+_
  simp_rw [separate,mul_add]; rw [sum_add_distrib]
  dsimp only [E]; push_cast; ring

end Radius
