import Round4.CountedCatalogue
import Round4.FullDiscrepancy

namespace Round4.Catalogue
open Finset Real
variable {M d r h J : Nat} [NeZero M]

def BalancedShape (r : Nat) (q : Shape (d+1) M) : Prop :=
  ∀ x≤M, |(∑ i, if (q i).val<x then (1:ℝ) else 0) - (d+2)*((x:ℝ)/M)| ≤ 13*√(r:ℝ)

def SeedBalance (r : Nat) (q : Shape (d+1) M) : Prop :=
  ∀ x≤M, |(∑ i, if (q i).val<x then (1:ℝ) else 0) - (d+2)*((x:ℝ)/M)| ≤ 13*√(r:ℝ)-1

omit [NeZero M] in
private theorem center_shift (s : SampleScale r M d h J) {x : Nat} (xm : x≤M) :
    let a := ((min x J:Nat):ℝ)/J - (x:ℝ)/M
    0≤a ∧ a≤(h:ℝ)/M := by
  have hm : h≤M := by have := s.cutoff; have := s.h_le_J; omega
  have j : (J:ℝ) = M-h := by rw [s.cutoff,Nat.cast_sub hm]
  have jp : 0<(J:ℝ) := by exact_mod_cast s.J_pos
  have mp : 0<(M:ℝ) := by linarith [show 0≤(h:ℝ) by positivity]
  by_cases small : x≤J
  · rw [min_eq_left small]
    have eq : (x:ℝ)/J-x/M=((x:ℝ)/J)*((h:ℝ)/M) := by
      field_simp; linear_combination -(x:ℝ)*j
    rw [eq]
    exact ⟨by positivity,mul_le_of_le_one_left (by positivity) ((div_le_one jp).mpr (by exact_mod_cast small))⟩
  · rw [min_eq_right (by omega : J≤x),div_self jp.ne']
    have lo : (x:ℝ)/M ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast xm)
    have cap : (M:ℝ)-x ≤ h := by
      have : (J:ℝ) ≤ x := by exact_mod_cast (show J≤x by omega)
      linarith
    refine ⟨by linarith,?_⟩
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ mp]; linarith

omit [NeZero M] in
private theorem mean_slack (s : SampleScale r M d h J) : (d:ℝ)*((h:ℝ)/M)+3 ≤ √(r:ℝ) := by
  have rr : (4096:ℝ) ≤ r := by exact_mod_cast s.roles
  have jp : 0<(J:ℝ) := by exact_mod_cast s.J_pos
  have jM : J≤M := s.cutoff ▸ Nat.sub_le ..
  have width : (h:ℝ)/M ≤ (h:ℝ)/J := div_le_div_of_nonneg_left (by positivity) jp (by exact_mod_cast jM)
  have root := sq_sqrt (show 0≤(r:ℝ) by positivity)
  have big : 64≤√(r:ℝ) := by nlinarith [sqrt_nonneg (r:ℝ)]
  have sc : (h:ℝ)/M*√(r:ℝ) ≤ 0.152 := (mul_le_mul_of_nonneg_right width (sqrt_nonneg _)).trans s.scaled
  have cap := mul_le_mul_of_nonneg_right sc (sqrt_nonneg (r:ℝ))
  have dr : (d:ℝ) ≤ r := by have := s.labels; exact_mod_cast (show d≤r by omega)
  have rewrite : (h:ℝ)/M*√(r:ℝ)*√(r:ℝ)=(h:ℝ)/M*r := by rw [mul_assoc,← sq,root]
  rw [rewrite] at cap
  nlinarith [mul_le_mul_of_nonneg_right dr (show 0≤(h:ℝ)/M by positivity)]

/-- Translate the iid discrepancy to the actual sorted, anchored zero-sum
shape, including thresholds in the unused terminal arc. -/
theorem balanced_after_sort (s : SampleScale r M d h J) {w : Fin d → ZMod M} {q : Shape (d+1) M} {perm}
    (dw : w ∈ truncatedDraws M J d) (anchor : q 0=0) (spells : Spells w q perm)
    (discrep : DrawDiscrepancy J r w) : SeedBalance r q := by
  intro x xm
  let y := min x J
  let I (v : Nat) : ℝ := if v<x then 1 else 0
  let F := ∑ i, if (w i).val<y then (1:ℝ) else 0
  have jp : 0<(J:ℝ) := by exact_mod_cast s.J_pos
  have hJ : J≤M := s.cutoff ▸ Nat.sub_le ..
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by have := s.J_pos; omega)
  have same (i) : I (w i).val = if (w i).val<y then 1 else 0 := by
    have small := (mem_truncated hJ _).mp (Fintype.mem_piFinset.mp dw i)
    simp [I,y,lt_min_iff,small]
  have values (i) : (q (perm i).succ).val = (completeSample w i).val := by
    have eq := congrArg ZMod.val (spells i); simpa [ZMod.val_natCast_of_lt (q _).isLt] using eq
  have count : (∑ i, I (q i).val) = I 0 + F + I (-∑ i, w i).val := by
    rw [Fin.sum_univ_succ,anchor,Fin.val_zero,← Equiv.sum_comp perm (fun j => I (q j.succ).val)]
    simp_rw [values]
    rw [Fin.sum_univ_castSucc]
    simp only [completeSample,Fin.lastCases_castSucc,Fin.lastCases_last,same,F]; ring
  have free := abs_le.mp (discrep y (min_le_right ..))
  change -_ ≤ F-d*((y:ℝ)/J) ∧ F-d*((y:ℝ)/J) ≤ _ at free
  have shift := center_shift s xm
  change 0≤(y:ℝ)/J-(x:ℝ)/M ∧ (y:ℝ)/J-(x:ℝ)/M ≤ (h:ℝ)/M at shift
  have lo := mul_nonneg (show 0≤(d:ℝ) by positivity) shift.1
  have hi := mul_le_mul_of_nonneg_left shift.2 (show 0≤(d:ℝ) by positivity)
  have slack := mean_slack s
  have nonneg : 0≤(x:ℝ)/M := by positivity
  have percent : (x:ℝ)/M ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast xm)
  have bits (v : Nat) : 0≤I v ∧ I v≤1 := by dsimp [I]; split_ifs <;> norm_num
  change |(∑ i, I (q i).val)-(d+2)*((x:ℝ)/M)| ≤ _
  rw [count,abs_le]
  constructor <;> nlinarith [(bits 0).1,(bits 0).2,(bits (-∑ i, w i).val).1,(bits (-∑ i, w i).val).2,
    show 0≤(d:ℝ)*((h:ℝ)/M) by positivity]

end Round4.Catalogue
