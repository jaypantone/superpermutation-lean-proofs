import Round4.MobileProbability
import Round4.PrivateLines

namespace Round4.AffineBlocks
open Finset Real Round4.Catalogue Round4.GuardPatterns Round4.GuardSampling
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M m d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def possibleMobile {x : Fin (d+3) ↪ K} {a : Line K} (q : Shape (d+1) M) (t : ZMod M)
    (b : Neighbour x a) (j u : Fin (d+2)) (h r T : Nat) (w : Guards x a ↪ Sites M) : Prop :=
  ∃ c : GuardPatterns.Choice (Fin (d+2)), c.mobile=u ∧
    LocalHit q (fun l => site w (privateGuards b l)) j c t h r T

set_option maxHeartbeats 600000 in
/-- Conditioning and multiplying the sixteen local estimates. Every new
factor is applied to the actual intersection of the previous events. -/
theorem sixteen_fixed {x : Fin (d+3) ↪ K} {a : Line K} (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (wide : (r:ℝ)*(4*r+2*(6500*r)+Fintype.card (Guards x a)+2)/M≤0.25)
    (q : Shape (d+1) M) (t : ZMod M) (blocks : Fin 16 ↪ Neighbour x a) (j u : Fin 16 → Fin (d+2)) :
    let Ω := Guards x a ↪ Sites M
    let all := (univ : Finset Ω).filter (fun w => ∀ i, possibleMobile q t (blocks i) (j i) (u i) h r (6500*r) w)
    (m:ℝ)^16*all.card ≤ (2^19*(r:ℝ))^16*Fintype.card Ω := by
  classical
  intro Ω all
  let E (I : Finset (Fin 16)) := (univ : Finset Ω).filter fun w => ∀ i∈I, possibleMobile q t (blocks i) (j i) (u i) h r (6500*r) w
  have cap (I : Finset (Fin 16)) : (m:ℝ)^I.card*(E I).card≤(2^19*(r:ℝ))^I.card*Fintype.card Ω := by
    induction I using Finset.induction_on with
    | empty => simp [E,Ω]
    | @insert i I absent ih =>
      obtain ⟨fresh,amount,privateTo⟩ := reserve_private blocks i
      have respects : OutsideInvariant (fresh.map (privateGuards (blocks i))) (E I) := by
        intro w hw v same
        apply mem_filter.mpr; refine ⟨mem_univ _,fun l hl => ?_⟩
        obtain ⟨c,mob,hit⟩ := (mem_filter.mp hw).2 l hl
        have coords (n) : site w (privateGuards (blocks l) n)=site v (privateGuards (blocks l) n) := by
          apply Fin.ext; exact congrArg (fun z : Sites M => z.val.val) (same _ (by
            rintro inside; obtain ⟨z,hz,eq⟩ := mem_map.mp inside
            apply privateTo z hz l (fun inv => absent (inv ▸ hl))
            exact mem_map.mpr ⟨n,mem_univ _,eq.symm⟩))
        exact ⟨c,mob,(funext coords) ▸ hit⟩
      have cut := (tester_costs s.labels s.roles).2 (6500*r) le_rfl
      have price := mobile_probability (S := Guards x a) s st mp (T := 6500*r) (by exact_mod_cast wide)
        q t (j i) (u i) (by simp) (privateGuards (blocks i)) fresh (s.labels ▸ amount) (E I) respects _ cut.1 cut.2
      have step : (m:ℝ)*(E (insert i I)).card≤(2^19*(r:ℝ))*(E I).card := by
        apply le_trans _ (price.trans_eq (by push_cast; ring))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Nat.cast_le.mpr; apply card_le_card; intro w hw
        have mem : ∀ a∈insert i I, possibleMobile q t (blocks a) (j a) (u a) h r (6500*r) w := (mem_filter.mp hw).2
        apply mem_filter.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,fun l hl => mem l (mem_insert_of_mem hl)⟩,mem i (mem_insert_self ..)⟩
      rw [card_insert_of_notMem absent,pow_succ,pow_succ]
      calc
        _ = (m:ℝ)^I.card*(m*(E (insert i I)).card) := by ring
        _ ≤ (m:ℝ)^I.card*((2^19*(r:ℝ))*(E I).card) := by gcongr
        _ = (2^19*(r:ℝ))*((m:ℝ)^I.card*(E I).card) := by ring
        _ ≤ (2^19*(r:ℝ))*((2^19*(r:ℝ))^I.card*Fintype.card Ω) := by gcongr
        _ = _ := by ring
  have final : E univ=all := by ext; simp [E,all]
  simpa only [card_univ,Fintype.card_fin,final] using cap univ

set_option exponentiation.threshold 400 in
/-- Equation (7). A bad placement has anonymous native/gap events on at
least sixteen distinct affine neighbours in a common window. Slots,
mobiles and marks vary, and the foreign catalogues are still unexposed. -/
theorem many_blocks_budget (x : Fin (d+3) ↪ K) (a : Line K) (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (short : M≤2*m)
    (wide : (r:ℝ)*(4*r+2*(6500*r)+Fintype.card (Guards x a)+2)/M≤0.25) (q : Shape (d+1) M) :
    let Ω := Guards x a ↪ Sites M
    let hits (w : Ω) (t : ZMod M) := univ.filter (fun b => ∃ j u, possibleMobile q t b j u h r (6500*r) w)
    let bad := (univ : Finset Ω).filter (fun w => ∃ t, 16≤(hits w t).card)
    (m:ℝ)^15*bad.card ≤ 2^305*(r*Fintype.card K:Nat)^16*(r:ℝ)^48*Fintype.card Ω := by
  classical
  intro Ω hits bad
  let F := Fin 16 → Neighbour x a × Fin (d+2) × Fin (d+2)
  let Q := (univ : Finset (ZMod M × F)).filter (fun p => Function.Injective (fun i => (p.2 i).1))
  let E (p : ZMod M × F) := (univ : Finset Ω).filter (fun w => ∀ i,
    possibleMobile q p.1 (p.2 i).1 (p.2 i).2.1 (p.2 i).2.2 h r (6500*r) w)
  have cover : bad⊆Q.biUnion E := by
    intro w hw
    obtain ⟨t,size⟩ := (mem_filter.mp hw).2
    let pick := (Fin.castLEEmb (size.trans_eq (Fintype.card_coe (hits w t)).symm)).trans
      (Fintype.equivFin (hits w t)).symm.toEmbedding
    have hit (i) : ∃ j u, possibleMobile q t (pick i).val j u h r (6500*r) w := (mem_filter.mp (pick i).property).2
    choose j u ok using hit
    exact mem_biUnion.mpr ⟨(t,fun i => ((pick i).val,j i,u i)),
      mem_filter.mpr ⟨mem_univ _,Subtype.val_injective.comp pick.injective⟩,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  have each (p) (hp : p∈Q) : (m:ℝ)^16*(E p).card≤(2^19*(r:ℝ))^16*Fintype.card Ω :=
    sixteen_fixed s st mp wide q p.1 ⟨_,(mem_filter.mp hp).2⟩ (fun i => (p.2 i).2.1) (fun i => (p.2 i).2.2)
  have count := (card_le_card cover).trans card_biUnion_le
  let W := r*Fintype.card K
  have tuples : Q.card≤(2*m)*(W*r^2)^16 := by
    apply (card_filter_le ..).trans; rw [card_univ,Fintype.card_prod,ZMod.card]
    apply Nat.mul_le_mul short
    simp only [F,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    apply Nat.pow_le_pow_left; apply Nat.mul_le_mul
    · simpa only [W,s.labels] using neighbour_count x a
    · rw [sq]; have dr := s.labels; exact Nat.mul_le_mul (by omega) (by omega)
  have sum : (m:ℝ)^16*bad.card≤(((2*m)*(W*r^2)^16:Nat):ℝ)*((2^19*(r:ℝ))^16*Fintype.card Ω) := by
    calc
      _ ≤ (m:ℝ)^16*∑ p∈Q, ((E p).card:ℝ) := by gcongr; exact_mod_cast count
      _ ≤ ∑ _p∈Q, ((2^19*(r:ℝ))^16*Fintype.card Ω) := by rw [mul_sum]; exact sum_le_sum each
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast mp : (0:ℝ)<m)).mp
  calc
    _ = (m:ℝ)^16*bad.card := by ring
    _ ≤ _ := sum
    _ = _ := by dsimp [W]; push_cast; ring

end Round4.AffineBlocks

