import Round4.GuardConditioning
import Round4.WindowSurvival

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue
variable {M r d h J G m : Nat} [NeZero M] {O : Type} [Fintype O]
attribute [local instance 10] Classical.propDecidable

private theorem protected_arc_decay (s : SampleScale r M d h J)
    (overhead : (r:ℝ)*(4*r+G+2)/M ≤ 0.009) {c : Nat} (enough : h-(4*r+G+2)≤c) :
    exp (-(d:ℝ)*(c:ℝ)/M) ≤ 1.01/(3*(r:ℝ)) := by
  have rr := s.roles
  have rp : 0<3*(r:ℝ) := by exact_mod_cast (show 0<3*r by omega)
  have mp : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have dr : (d:ℝ) ≤ r := by have := s.labels; exact_mod_cast (show d≤r by omega)
  have ht : (h:ℝ) ≤ c+(4*r+G+2) := by exact_mod_cast (show h≤c+(4*r+G+2) by omega)
  have scaled := mul_le_mul_of_nonneg_left ht (show 0≤(d:ℝ) by positivity)
  have corr := mul_le_mul_of_nonneg_right dr (show 0≤4*(r:ℝ)+G+2 by positivity)
  have limit := s.exponent
  rw [← mul_div_assoc,le_div_iff₀ mp] at limit
  rw [div_le_iff₀ mp] at overhead
  have exponent : -(d:ℝ)*c/M ≤ 0.009-log (3*(r:ℝ)) := by rw [div_le_iff₀ mp]; nlinarith
  have expBound : exp (0.009:ℝ) ≤ 1.01 := by
    have lower := add_one_le_exp (-0.009)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at lower; linarith
  apply (exp_le_exp.mpr exponent).trans
  rw [exp_sub,exp_log rp]; gcongr

abbrev Sites (M : Nat) [NeZero M] := (univ.erase (0 : ZMod M))
abbrev GuardDraw (O : Type) (d M : Nat) [NeZero M] := (O ⊕ Fin (d+1)) ↪ Sites M

/-- A fixed block, mobile and mark in the original uniform guard law.
The outside guards fix the marked site and can affect the scalar test. -/
noncomputable def disjointHits (O : Type) [Fintype O] (d M : Nat) [NeZero M] (t B : Nat)
    (mark : (O ↪ Sites M) → ZMod M)
    (offset : (O ↪ Sites M) → (Fin d → ZMod M) → ZMod M) : Finset (GuardDraw O d M) :=
  univ.filter fun w =>
    let p := splitGuards (Sites M) O (Fin (d+1)) w
    p.2 ∈ screened (available (Sites M) p.1) (precedingArc (mark p.1) t) B (offset p.1)

/-- Integrate the empty-arc and scalar tests together over the original
injection space. The foreign catalogue is absent from this screen. -/
theorem disjoint_choice_loss (s : SampleScale r M d h J) (tot : G=Fintype.card O+d+1)
    (stage : M=m+G) (mp : 0<m) (overhead : (r:ℝ)*(4*r+G+2)/M ≤ 0.009)
    (B : Nat) (mark : (O ↪ Sites M) → ZMod M)
    (offset : (O ↪ Sites M) → (Fin d → ZMod M) → ZMod M) :
    (m:ℝ)*(disjointHits O d M (h-4*r) B mark offset).card ≤
      (2*(B:ℝ)+1)*(1.01/(3*(r:ℝ)))*Fintype.card (GuardDraw O d M) := by
  classical
  let U := Sites M
  let P := GuardDraw O d M
  let split := splitGuards U O (Fin (d+1))
  let E (y : O ↪ U) := screened (available U y) (precedingArc (mark y) (h-4*r)) B (offset y)
  let H := disjointHits O d M (h-4*r) B mark offset
  have hit : H.image split = univ.sigma E := by
    ext p; constructor
    · intro hp; obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
      exact mem_sigma.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
    · intro hp; refine mem_image.mpr ⟨split.symm p,mem_filter.mpr ⟨mem_univ _,?_⟩,split.apply_symm_apply p⟩
      change (split (split.symm p)).2 ∈ E (split (split.symm p)).1
      rw [split.apply_symm_apply]; exact (mem_sigma.mp hp).2
  have hc : H.card = ∑ y, (E y).card := by
    simpa [card_image_of_injective _ split.injective,card_sigma] using congrArg card hit
  have all : Fintype.card P = ∑ y : O ↪ U, Fintype.card (Fin (d+1) ↪ available U y) := by
    rw [Fintype.card_congr split,Fintype.card_sigma]
  have cap (y : O ↪ U) : (m:ℝ)*(E y).card ≤
      (2*(B:ℝ)+1)*(1.01/(3*(r:ℝ)))*Fintype.card (Fin (d+1) ↪ available U y) := by
    have ac : (available U y).card=m+d := by
      rw [available_card]; dsimp only [U,Sites]
      rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]; omega
    have span := available_in_arc y (mark y) (h-4*r) (by have := s.h_le_J; have := s.cutoff; omega)
    have c := protected_arc_decay s overhead (le_trans (by omega : h-(4*r+G+2)≤h-4*r-(Fintype.card O+1)) span)
    have first := screened_guard_loss (available U y) (precedingArc (mark y) (h-4*r)) B (offset y) (by omega)
    rw [show (available U y).card-d=m by omega] at first
    exact first.trans (by gcongr)
  change (m:ℝ)*H.card ≤ _*Fintype.card P
  rw [hc,all,Nat.cast_sum,Nat.cast_sum,mul_sum,mul_sum]
  exact sum_le_sum (fun y _ => cap y)

end Round4.GuardSampling
