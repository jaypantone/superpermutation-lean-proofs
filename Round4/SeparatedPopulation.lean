import Round4.ModularPopulation
import Round4.PhysicalCatalogue

namespace Round4.Catalogue
open Finset
variable {M d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def SeparatedDraw (r : Nat) (w : Fin d → ZMod M) : Prop :=
  ¬DifferenceHit (6*(1000000*r^2)+20) w ∧
  ¬ScaledHit (1024*r^3) (1 : ZMod M) w ∧ ¬ScaledHit (1024*r^3) (-((d+1:Nat):ZMod M)) w

/-- Over sixty percent of the truncated draws satisfy the preliminary
geometry and all indexed and scaled separation requirements. -/
theorem separated_population (s : SampleScale r M d h J) (div : r ∣ M)
    (big : 1000000000000*r^6 ≤ M) (unit : IsUnit ((d+1:Nat):ZMod M)) :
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
  let A := D.filter (DifferenceHit (6*(1000000*r^2)+20))
  let S (u : ZMod M) := D.filter (ScaledHit (1024*r^3) u)
  let u : ZMod M := -((n+1+1:Nat):ZMod M)
  let H := D.filter fun w => Preliminary r h J w ∧ SeparatedDraw r w
  have cover : G ⊆ ((H∪A)∪S 1)∪S u := by
    intro w hw
    obtain ⟨mem,pre⟩ := mem_filter.mp hw
    by_cases ha : DifferenceHit (6*(1000000*r^2)+20) w
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,ha⟩)))
    by_cases hb : ScaledHit (1024*r^3) (1:ZMod M) w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,hb⟩))
    by_cases hc : ScaledHit (1024*r^3) u w
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,hc⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem,pre,ha,hb,hc⟩)))
  have size : G.card ≤ H.card + A.card + (S 1).card + (S u).card := by
    have := card_le_card cover; have := card_union_le H A; have := card_union_le (H∪A) (S 1)
    have := card_union_le ((H∪A)∪S 1) (S u); omega
  have cast := (Nat.cast_le (α := ℝ)).mpr size; push_cast at cast
  have prelim : 0.61*(J:ℝ)^(n+1) ≤ (G.card:ℝ) := preliminary_population s div
  have inc : n+3 ≤ r := by omega
  have rr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1≤r by omega)
  have room : 1000000000000*(r:ℝ)^6 ≤ M := by exact_mod_cast big
  have power (a b : Nat) (le : a≤b) : (r:ℝ)^a ≤ (r:ℝ)^b := pow_le_pow_right₀ rr' le
  have index : (A.card:ℝ) ≤ 0.001*(J:ℝ)^(n+1) := by
    have ct := indexed_difference_loss (M := M) J (6*(1000000*r^2)+20) (by omega : 4≤n+1) hJ
    have bn := (Nat.cast_le (α := ℝ)).mpr (ct.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left inc 4))))
    push_cast at bn
    have cap : (r:ℝ)^4*(4*(2*(6*(1000000*r^2)+20)+1)) ≤ 0.001*J := by nlinarith [power 4 6 (by decide)]
    apply bn.trans; rw [pow_succ (J:ℝ)]; nlinarith [mul_le_mul_of_nonneg_right cap (show 0≤(J:ℝ)^n by positivity)]
  have scaled (a : ZMod M) (ha : IsUnit a) : ((S a).card:ℝ) ≤ 0.001*(J:ℝ)^(n+1) := by
    have ct := scaled_difference_loss (M := M) J (1024*r^3) (by omega : 4≤n+1) hJ a ha
    have bn := (Nat.cast_le (α := ℝ)).mpr (ct.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left inc 2))))
    push_cast at bn
    have cap : (r:ℝ)^2*(4*(2*(1024*r^3)+1)) ≤ 0.001*J := by nlinarith [power 2 6 (by decide),power 5 6 (by decide)]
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
    rw [eq,sub_self,mul_zero]; simpa using mem_signedBox (M := M) (1024*r^3) 0 (by simp)
  constructor
  · intro i j eq; by_contra ne
    exact safe i.succ j.succ (Fin.succ_injective _ |>.ne ne) (by simpa [labelledSite] using eq)
  · intro i eq
    exact safe i.succ 0 (Fin.succ_ne_zero _) (by simpa [labelledSite] using eq)

end Round4.Catalogue
