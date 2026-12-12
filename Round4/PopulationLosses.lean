import Round4.WindowSurvival
import Round4.BinPopulation
import Round4.LineSpacings

namespace Round4.Catalogue
open Finset Real
variable {M d r h J : Nat} [NeZero M]

def DepFits (J : Nat) (w : Fin d → ZMod M) : Prop := -∑ i, w i ∈ truncatedSites M J

def TerminalHit (J h : Nat) (w : Fin d → ZMod M) : Prop := ∃ i, J-h ≤ (w i).val

def WithinBins (r : Nat) (w : Fin d → ZMod M) : Prop :=
  let L := 1000000*r
  ∀ i, let v := completeSample w i
       9 < v.val%L ∧ v.val%L+9<L ∧ v.val+9<M

/-- On a draw with injective sites inside the truncation, an exceptional
sorted index supplies this unordered-set witness. -/
def RawPairEvent (r h J : Nat) (w : Fin d → ZMod M) : Prop :=
  let q := completeSample w
  Function.Injective q ∧ ordinarySites q ⊆ truncatedSites M J ∧
    ∃ u v, PairWitness r h (ordinarySites q) u v

attribute [local instance 10] Classical.propDecidable

omit [NeZero M] in
theorem sample_height_large (s : SampleScale r M d h J) : 30*r+2 < h := by
  have dd := s.labels; have rr := s.roles
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have mp : 0<(M:ℝ) := by have := s.cutoff; have := s.J_pos; exact_mod_cast (show 0<M by omega)
  have b : (0.5:ℝ) ≤ log (3*(r:ℝ)) := by
    have rr' : (4096:ℝ) ≤ r := by exact_mod_cast rr
    have inv : (3*(r:ℝ))⁻¹ ≤ 0.5 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
    linarith [one_sub_inv_le_log_of_pos (show 0<3*(r:ℝ) by positivity)]
  have hmul := b.trans s.exponent
  rw [← mul_div_assoc,le_div_iff₀ mp] at hmul
  have dr : (d:ℝ) ≤ r := by exact_mod_cast (show d≤r by omega)
  have big := s.stage
  by_contra! short
  have cap : (d:ℝ)*(h:ℝ) ≤ (r:ℝ)*(30*r+2) := by
    apply mul_le_mul dr _ (by positivity) rp.le; exact_mod_cast short
  have rr' : (4096:ℝ) ≤ r := by exact_mod_cast rr
  nlinarith [sq_nonneg ((r:ℝ)-1)]

omit [NeZero M] in
private theorem J_large (s : SampleScale r M d h J) : 0.997*(M:ℝ) ≤ J := by
  have mp : 0<(M:ℝ) := by have := s.J_pos; have := s.cutoff; exact_mod_cast (show 0<M by omega)
  have hh := (div_le_iff₀ mp).mp s.width
  have hm : h ≤ M := by have := s.h_le_J; have := s.cutoff; omega
  rw [s.cutoff,Nat.cast_sub hm]; linarith

private theorem window_power {J u n : Nat} (c : ℝ) (jp : 0<J)
    (ratio : (((J-u:Nat):ℝ)/J)^n ≤ c) : ((J-u:Nat):ℝ)^n ≤ c*(J:ℝ)^n := by
  rw [div_pow,div_le_iff₀ (by positivity : 0<(J:ℝ)^n)] at ratio
  exact ratio

/-- Loss of site, terminal-band, line-spacing, bin and exceptional-index
tests, all relative to the same finite law of truncated independent draws. -/
theorem population_losses (s : SampleScale r M d h J) (div : r ∣ M) :
    let D := truncatedDraws M J d
    (((D.filter fun w => ¬DepFits J w).card:ℝ) ≤ 0.003*(J:ℝ)^d) ∧
    (((D.filter fun w => ¬TerminalHit J h w).card:ℝ) ≤ 0.0001*(J:ℝ)^d) ∧
    (((D.filter fun w => ¬LineMesh J (h-30*r) w).card:ℝ) ≤ 0.335*(J:ℝ)^d) ∧
    (((D.filter fun w => ¬WithinBins r w).card:ℝ) ≤ 0.001*(J:ℝ)^d) ∧
    (((D.filter (RawPairEvent r h J)).card:ℝ) ≤ 0.048*(J:ℝ)^d) := by
  classical
  have rr := s.roles; have dd := s.labels
  have hJ : J≤M := s.cutoff ▸ Nat.sub_le ..
  have jp := s.J_pos
  have jp' : 0<(J:ℝ) := by exact_mod_cast jp
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have size := s.stage
  have ⟨endWindow,lineWindow,pairWindow⟩ := window_numeric s
  have hrh := sample_height_large s
  let L := 1000000*r
  have nD : 2≤d := by omega
  obtain ⟨n,nd⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
  subst d
  dsimp only
  have dep := dependent_site_loss (d := n+1) J hJ (truncatedSites M J)ᶜ
  have cards : (truncatedSites M J)ᶜ.card = h := by
    rw [card_compl,truncated_card _ hJ,ZMod.card]
    have := s.cutoff; have := s.h_le_J; omega
  simp only [mem_compl,cards] at dep
  have lineCut : h-30*r<J := by have := s.h_le_J; omega
  have lines := line_spacing_loss (d := n+1) J (h-30*r) hJ lineCut
  have bins := bin_population_loss (d := n+1) J L (9) hJ (by dsimp [L]; positivity)
  have pairs := raw_exception_bound (M := M) (n+2) J r h (by omega) hJ (by omega) div (by omega) (fun _ => True)
  simp only [true_and,show n+2-2=n by omega] at pairs
  rw [show n+2-1=n+1 by omega] at lineWindow
  rw [show n+2-2=n by omega] at pairWindow
  refine ⟨?_,?_,?_,?_,?_⟩
  · have upper : (((truncatedDraws M J (n+2)).filter fun w => ¬DepFits J w).card:ℝ) ≤ (h:ℝ)*(J:ℝ)^(n+1) := by
      have cast := (Nat.cast_le (α := ℝ)).mpr dep
      push_cast at cast
      convert cast using 1
      congr 2; ext w
      rw [mem_filter,mem_filter]
      change (w ∈ truncatedDraws M J (n+2) ∧ ¬((-∑ i, w i) ∈ truncatedSites M J)) ↔ _
      rfl
    apply upper.trans
    have cap := (div_lt_iff₀ jp').mp s.dependent
    calc
      _ ≤ (0.003*J)*(J:ℝ)^(n+1) := by gcongr
      _ = _ := by rw [pow_succ (J:ℝ) (n+1)]; ring
  · have count : ((truncatedDraws M J (n+2)).filter fun w => ¬TerminalHit J h w).card = (J-h)^(n+2) := by
      simpa only [TerminalHit,not_exists,not_le] using upper_band_loss (d := n+2) J h hJ
    rw [count,Nat.cast_pow]
    apply (window_power _ jp endWindow).trans
    gcongr
    rw [div_le_iff₀ (by positivity)]
    have rr' : (4096:ℝ) ≤ r := by exact_mod_cast rr
    linarith
  · let U := J-(h-30*r)
    have uc : (U:ℝ) ≤ J := by exact_mod_cast Nat.sub_le J (h-30*r)
    have cap : ((U:ℝ)^(n+1)) ≤ 1.005/(3*(r:ℝ))*(J:ℝ)^(n+1) := window_power _ jp lineWindow
    have direct : (((truncatedDraws M J (n+2)).filter fun w => ¬LineMesh J (h-30*r) w).card:ℝ)
        ≤ (U:ℝ)^(n+2)+((n:ℝ)+2)*J*(U:ℝ)^(n+1) := by exact_mod_cast lines
    have dr : (n:ℝ)+3≤r := by exact_mod_cast (show n+3≤r by omega)
    apply direct.trans
    calc
      _ ≤ ((n:ℝ)+3)*J*(U:ℝ)^(n+1) := by
        rw [pow_succ (U:ℝ) (n+1)]; nlinarith [mul_le_mul_of_nonneg_left uc (show 0≤(U:ℝ)^(n+1) by positivity)]
      _ ≤ (r:ℝ)*J*(1.005/(3*(r:ℝ))*(J:ℝ)^(n+1)) := by gcongr
      _ = _ := by rw [pow_succ (J:ℝ) (n+1)]; field_simp; ring
  · have count : ((truncatedDraws M J (n+2)).filter fun y => ¬WithinBins r y).card ≤
        (n+3)*((M/L+2)*(2*(9)+1))*J^(n+1) := by
      simpa [WithinBins,L] using bins
    have mb : (M/L:Nat)*L ≤ M := Nat.div_mul_le_self _ _
    have mbr : ((M/L:Nat):ℝ)*(1000000*(r:ℝ)) ≤ M := by exact_mod_cast mb
    have rr' : (4096:ℝ) ≤ r := by exact_mod_cast rr
    have c : ((n:ℝ)+3) * ((((M/L:Nat):ℝ)+2)*(2*(9)+1)) ≤ 0.001*J := by
      calc
        _ ≤ (r:ℝ)*((((M/L:Nat):ℝ)+2)*(19:ℝ)) := by
          have dr : (n:ℝ)+3≤r := by exact_mod_cast (show n+3≤r by omega)
          gcongr <;> norm_num
        _ ≤ _ := by nlinarith [J_large s]
    have cast := (Nat.cast_le (α := ℝ)).mpr count
    push_cast at cast
    apply cast.trans
    rw [pow_succ (J:ℝ) (n+1)]
    calc
      _ ≤ (0.001*J)*(J:ℝ)^(n+1) := by
        rw [show (2:ℝ)*9+1=19 by norm_num] at c
        exact mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by ring
  · let E := ((truncatedDraws M J (n+2)).filter (RawPairEvent r h J))
    let U := J-(h-6)
    have ct : E.card ≤ (n+3)*((n+2)*(6*h^2)*U^n) := by
      apply Nat.le_of_mul_le_mul_left (c := n+2-1) _ (by omega)
      convert pairs using 1
      · congr 2
        ext w; simp [E,RawPairEvent,truncatedDraws]
      · dsimp [U]; ring
    have cast := (Nat.cast_le (α := ℝ)).mpr ct
    push_cast at cast
    have dr1 : (n:ℝ)+3≤r := by exact_mod_cast (show n+3≤r by omega)
    have dr2 : (n:ℝ)+2≤r := by linarith
    have root := sq_sqrt rp.le
    have sc := mul_self_le_mul_self (show 0 ≤ (h:ℝ)/J*√(r:ℝ) by positivity) s.scaled
    have sh : (r:ℝ)*(h:ℝ)^2 ≤ 0.152^2*(J:ℝ)^2 := by
      have er : ((h:ℝ)/J*√(r:ℝ))*((h:ℝ)/J*√(r:ℝ)) = (r:ℝ)*(h:ℝ)^2/(J:ℝ)^2 := by
        field_simp; linear_combination (h:ℝ)^2*root
      rw [er,div_le_iff₀ (by positivity)] at sc; nlinarith
    have cap : (U:ℝ)^n ≤ 1.01/(3*(r:ℝ))*(J:ℝ)^n := window_power _ jp pairWindow
    apply cast.trans
    calc
      _ ≤ (r:ℝ)*(r*(6*(h:ℝ)^2)*(1.01/(3*(r:ℝ))*(J:ℝ)^n)) := by gcongr
      _ = (6*1.01/3)*((r:ℝ)*(h:ℝ)^2)*(J:ℝ)^n := by field_simp
      _ ≤ (6*1.01/3)*(0.152^2*(J:ℝ)^2)*(J:ℝ)^n := by gcongr
      _ ≤ _ := by rw [pow_add]; nlinarith [mul_nonneg (sq_nonneg (J:ℝ)) (show 0≤(J:ℝ)^n by positivity)]

end Round4.Catalogue
