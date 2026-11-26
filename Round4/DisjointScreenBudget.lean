import Round4.DisjointScreen
import Round4.SectionOne

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue
variable {M r d h J G m : Nat} [NeZero M] {O : Type} [Fintype O]
attribute [local instance 10] Classical.propDecidable

/-- The paper's field-width bound and stage size pay for the fixed guards
and shortened arc in the disjoint-screen exponent. -/
theorem disjoint_overhead {R : Nat} (rR : r≤R) (positive : 0<r) (width : G≤2^24*R^3)
    (stage : 1000000000000*R^6 ≤ M) : (r:ℝ)*(4*r+G+2)/M ≤ 0.009 := by
  have rR' : (r:ℝ) ≤ R := by exact_mod_cast rR
  have R1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1≤R by omega)
  have mp : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have size : 1000000000000*(R:ℝ)^6 ≤ M := by exact_mod_cast stage
  have maxG : (G:ℝ) ≤ 2^24*(R:ℝ)^3 := by exact_mod_cast width
  rw [div_le_iff₀ mp]
  calc
    _ ≤ (R:ℝ)*(4*R+2^24*(R:ℝ)^3+2) := by gcongr
    _ ≤ _ := by
      have power (a : Nat) (ha : a≤6) := pow_le_pow_right₀ R1 ha
      have e := power 1 (by decide); rw [pow_one] at e
      nlinarith [power 2 (by decide),power 4 (by decide)]

omit [NeZero M] in
private theorem one_choice_budget (s : SampleScale r M d h J) :
    let B := 112*r*⌈√(r:ℝ)⌉₊
    (2*(B:ℝ)+1)*(1.01/(3*(r:ℝ))) ≤ 80*√(r:ℝ) := by
  have rr : (4096:ℝ) ≤ r := by exact_mod_cast s.roles
  have sr := Real.sq_sqrt (show 0≤(r:ℝ) by positivity)
  have root : 64≤√(r:ℝ) := by nlinarith [sqrt_nonneg (r:ℝ)]
  have ceil := Nat.ceil_lt_add_one (sqrt_nonneg (r:ℝ))
  have cap : 112*(r:ℝ)*⌈√(r:ℝ)⌉₊ ≤ 114*(r:ℝ)*√(r:ℝ) := by
    have b := mul_le_mul_of_nonneg_left (show 112*(⌈√(r:ℝ)⌉₊:ℝ) ≤ 114*√(r:ℝ) by linarith) (show 0≤(r:ℝ) by positivity)
    linarith
  dsimp only; push_cast
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<3*(r:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left root (show 0≤(r:ℝ) by positivity)]

/-- Equation (4) for the union of the scalar-and-empty-arc screens. Each
choice can have its own mark, tester offset and relabelling of the *same*
uniform space of guard placements. -/
theorem disjoint_screen_budget {C Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (s : SampleScale r M d h J) (tot : G=Fintype.card O+d+1) (stage : M=m+G) (mp : 0<m)
    (overhead : (r:ℝ)*(4*r+G+2)/M ≤ 0.009) (D : Nat)
    (choices : Finset C) (count : choices.card ≤ D^2*r^2) (order : C → Ω ≃ GuardDraw O d M)
    (mark : C → (O ↪ Sites M) → ZMod M) (offset : C → (O ↪ Sites M) → (Fin d → ZMod M) → ZMod M) :
    let B := 112*r*⌈√(r:ℝ)⌉₊
    let hits := choices.biUnion fun c => (disjointHits O d M (h-4*r) B (mark c) (offset c)).image (order c).symm
    (m:ℝ)*hits.card ≤ 80*(D:ℝ)^2*(r:ℝ)^2*√(r:ℝ)*Fintype.card Ω := by
  classical
  let B := 112*r*⌈√(r:ℝ)⌉₊
  let E (c : C) := (disjointHits O d M (h-4*r) B (mark c) (offset c)).image (order c).symm
  have each (c : C) : (m:ℝ)*(E c).card ≤ 80*√(r:ℝ)*Fintype.card Ω := by
    dsimp [E]; rw [card_image_of_injective _ (order c).symm.injective]
    have b := disjoint_choice_loss s tot stage mp overhead B (mark c) (offset c)
    rw [← Fintype.card_congr (order c)] at b
    exact b.trans (mul_le_mul_of_nonneg_right (one_choice_budget s) (by positivity))
  have ct := card_biUnion_le (s := choices) (t := E)
  have cr := (Nat.cast_le (α := ℝ)).mpr ct
  rw [Nat.cast_sum] at cr
  change (m:ℝ)*(choices.biUnion E).card ≤ _
  calc
    _ ≤ (m:ℝ)*∑ c∈choices, ((E c).card:ℝ) := mul_le_mul_of_nonneg_left cr (by positivity)
    _ ≤ ∑ _c∈choices, (80*√(r:ℝ)*Fintype.card Ω) := by
      rw [mul_sum]; exact sum_le_sum (fun c _ => each c)
    _ = (choices.card:ℝ)*(80*√(r:ℝ)*Fintype.card Ω) := by simp [nsmul_eq_mul]
    _ ≤ ((D:ℝ)^2*r^2)*(80*√(r:ℝ)*Fintype.card Ω) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast count
    _ = _ := by ring

end Round4.GuardSampling
