import Round4.ModularPopulation
import Round4.PhysicalCatalogue

namespace Round4.Catalogue
open Finset
variable {M d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

noncomputable def radial (r : ℕ) := r

theorem radial_ge (r : ℕ) : r ≤ radial r := le_rfl 

theorem radial_stage (r M : ℕ) (big : 2^120*r^2*radial r ≤ M) : 2^120*r^3 ≤ M := by
  calc
    _ = 2^120*r^2*r := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (radial_ge r)).trans big

def SeparatedDraw (r : Nat) (w : Fin d → ZMod M) : Prop :=
  (¬DifferenceHit 32 w ∧ ¬AnchorHit (6*(1000000*r)+32) w) ∧
  ¬ScaledHit (2^70*radial r) (1 : ZMod M) w ∧ ¬ScaledHit (2^70*radial r) (-((d+1:Nat):ZMod M)) w

/-- Over sixty percent of the truncated draws satisfy the preliminary
geometry and all indexed and scaled separation requirements. -/
theorem separated_population (s : SampleScale r M d h J) (div : r ∣ M)
    (big : 2^120*r^2*radial r ≤ M) (unit : IsUnit ((d+1:Nat):ZMod M)) :
    let D := truncatedDraws M J d
    0.60*(J:ℝ)^d ≤ ((D.filter fun w => Preliminary r h J w ∧ SeparatedDraw r w).card:ℝ) := by
  classical
  have rr := s.roles; have dd := s.labels
  have hJ : J≤M := s.cutoff ▸ Nat.sub_le ..
  have hJM : (0.997:ℝ)*M ≤ J := by
    have hm : h≤M := by have := s.cutoff; have := s.h_le_J; omega
    have mp : 0<(M:ℝ) := by have := s.J_pos; exact_mod_cast (show 0<M by omega)
    have t := (div_le_iff₀ mp).mp s.width
    rw [s.cutoff,Nat.cast_sub hm]; linarith
  obtain ⟨n,nd⟩ : ∃ n, d=n+1 := ⟨d-1,by omega⟩
  subst d
  let D := truncatedDraws M J (n+1)
  let G := D.filter (Preliminary r h J)
  let A1 := D.filter (DifferenceHit 32)
  let A2 := D.filter (AnchorHit (6*(1000000*r)+32))
  let A := A1 ∪ A2
  let S (u : ZMod M) := D.filter (ScaledHit (2^70*radial r) u)
  let u : ZMod M := -((n+1+1:Nat):ZMod M)
  let H := D.filter fun w => Preliminary r h J w ∧ SeparatedDraw r w
  have cover : G ⊆ ((H∪A)∪S 1)∪S u := by
    intro w hw
    obtain ⟨mem,pre⟩ := mem_filter.mp hw
    have haa : w ∈ A → w ∈ ((H∪A)∪S 1)∪S u :=
      fun hw' => mem_union_left _ (mem_union_left _ (mem_union_right _ hw'))
    by_cases ha : DifferenceHit 32 w
    · exact haa (mem_union_left _ (mem_filter.mpr ⟨mem,ha⟩))
    by_cases ht : AnchorHit (6*(1000000*r)+32) w
    · exact haa (mem_union_right _ (mem_filter.mpr ⟨mem,ht⟩))
    by_cases hb : ScaledHit (2^70*radial r) (1:ZMod M) w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,hb⟩))
    by_cases hc : ScaledHit (2^70*radial r) u w
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,hc⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,pre,⟨ha,ht⟩,hb,hc⟩)))
  have size : G.card ≤ H.card + A.card + (S 1).card + (S u).card := by
    have := card_le_card cover; have := card_union_le H A; have := card_union_le (H∪A) (S 1)
    have := card_union_le ((H∪A)∪S 1) (S u); omega
  have cast := (Nat.cast_le (α := ℝ)).mpr size; push_cast at cast
  have prelim : 0.61*(J:ℝ)^(n+1) ≤ (G.card:ℝ) := preliminary_population s div
  have inc : n+3 ≤ r := by omega
  have rr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1≤r by omega)
  have wide : 2^120*(r:ℝ)^2*(radial r:ℝ) ≤ M := by exact_mod_cast big
  have room : 2^120*(r:ℝ)^3 ≤ M := by exact_mod_cast radial_stage _ _ big
  have power (a b : Nat) (le : a≤b) : (r:ℝ)^a ≤ (r:ℝ)^b := pow_le_pow_right₀ rr' le
  have index₁ : (A1.card:ℝ) ≤ 0.001*(J:ℝ)^(n+1) := by
    have ct := indexed_difference_loss (M := M) J 32 (by omega : 4≤n+1) hJ
    have bn := (Nat.cast_le (α := ℝ)).mpr (ct.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left inc 3))))
    push_cast at bn
    have cap : (r:ℝ)^3*(8*(2*32+1)) ≤ 0.001*J := by nlinarith [power 3 3 (by decide)]
    apply bn.trans; rw [pow_succ (J:ℝ)]; nlinarith [mul_le_mul_of_nonneg_right cap (show 0≤(J:ℝ)^n by positivity)]
  have index₂ : (A2.card:ℝ) ≤ 0.001*(J:ℝ)^(n+1) := by
    have ct := anchor_loss (M := M) J (6*(1000000*r)+32) (by omega : 4≤n+1) hJ
    have bn := (Nat.cast_le (α := ℝ)).mpr (ct.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left inc 2))))
    push_cast at bn
    have cap : (r:ℝ)^2*(4*(2*(6*(1000000*r)+32)+1)) ≤ 0.001*J := by nlinarith [power 2 3 (by decide)]
    apply bn.trans; rw [pow_succ (J:ℝ)]; nlinarith [mul_le_mul_of_nonneg_right cap (show 0≤(J:ℝ)^n by positivity)]
  have index : (A.card:ℝ) ≤ (A1.card:ℝ) + A2.card := by exact_mod_cast card_union_le A1 A2
  have scaled (a : ZMod M) (ha : IsUnit a) : ((S a).card:ℝ) ≤ 0.001*(J:ℝ)^(n+1) := by
    have ct := scaled_difference_loss (M := M) J (2^70*radial r) (by omega : 4≤n+1) hJ a ha
    have bn := (Nat.cast_le (α := ℝ)).mpr (ct.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left inc 2))))
    push_cast at bn
    have cap : (r:ℝ)^2*(4*(2*(2^70*radial r)+1)) ≤ 0.001*J := by nlinarith [power 2 3 (by decide),power 3 3 (by decide)]
    apply bn.trans; rw [pow_succ (J:ℝ)]; nlinarith [mul_le_mul_of_nonneg_right cap (show 0≤(J:ℝ)^n by positivity)]
  change 0.60*(J:ℝ)^(n+1) ≤ (H.card:ℝ)
  linarith [scaled 1 isUnit_one,scaled u unit.neg,show 0≤(J:ℝ)^(n+1) by positivity]

omit [NeZero M] in
/-- Unscaled separation enforces both distinctness of labelled ordinary
sites and avoidance of the anchor prior to sorting. -/
theorem separated_labels {r : Nat} {w : Fin d → ZMod M} (sep : SeparatedDraw r w) :
    Function.Injective (completeSample w) ∧ ∀ i, completeSample w i ≠ 0 := by
  have safe (a b : Fin (d+2)) (ab : a≠b) : labelledSite w a ≠ labelledSite w b := by
    intro eq; apply sep.2.1; refine ⟨a,b,ab,?_⟩
    rw [eq,sub_self,mul_zero]
    have zero := mem_signedBox (M := M) (2^70*radial r) 0 (by rw [abs_zero]; exact Int.natCast_nonneg _)
    rw [Int.cast_zero] at zero
    exact zero
  constructor
  · intro i j eq; by_contra ne
    exact safe i.succ j.succ (Fin.succ_injective _ |>.ne ne) (by simpa [labelledSite] using eq)
  · intro i eq
    exact safe i.succ 0 (Fin.succ_ne_zero _) (by simpa [labelledSite] using eq)

end Round4.Catalogue
