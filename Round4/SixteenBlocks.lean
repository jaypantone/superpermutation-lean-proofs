import Round4.MobileProbability
import Round4.PrivateLines

namespace Round4.AffineBlocks
open Finset Real Round4.Catalogue Round4.GuardPatterns Round4.GuardSampling
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M m d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def possibleMobile {x : Fin (d+3) ≃ Option K} {a : Line K} (q : Shape (d+1) M) (t : ZMod M)
    (b : Neighbour x a) (j u : Fin (d+2)) (h r T : Nat) (w : Guards x a ↪ Sites M) : Prop :=
  ∃ c : GuardPatterns.Choice (Fin (d+2)), c.mobile=u ∧
    LocalHit q (fun l => site w (privateGuards b l)) j c t h r T

set_option maxHeartbeats 1800000 in
/-- Conditioning and multiplying the local estimates. Every new
factor is applied to the actual intersection of the previous events. -/
theorem joint_fixed {ν : ℕ} {x : Fin (d+3) ≃ Option K} {a : Line K} (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (large : ν+1 ≤ allowanceLoss r) {T : ℕ} (tiny : T ≤ 2^60*r)
    (wide : (r:ℝ)*(4*r+2*(T)+Fintype.card (Guards x a)+2)/M≤0.25)
    (q : Shape (d+1) M) (t : ZMod M) (blocks : Fin (ν+1) ↪ Neighbour x a) (j u : Fin (ν+1) → Fin (d+2)) :
    let Ω := Guards x a ↪ Sites M
    let all := (univ : Finset Ω).filter (fun w => ∀ i, possibleMobile q t (blocks i) (j i) (u i) h r (T) w)
    (m:ℝ)^(ν+1)*all.card ≤ (2^67*(r:ℝ))^(ν+1)*Fintype.card Ω := by
  classical
  intro Ω all
  let E (I : Finset (Fin (ν+1))) := (univ : Finset Ω).filter fun w => ∀ i∈I, possibleMobile q t (blocks i) (j i) (u i) h r (T) w
  have cap (I : Finset (Fin (ν+1))) : (m:ℝ)^I.card*(E I).card≤(2^67*(r:ℝ))^I.card*Fintype.card Ω := by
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
      have cut := (tester_costs s.labels s.roles).2 T tiny
      have price := mobile_probability (S := Guards x a) s st mp (T := T) (by exact_mod_cast wide)
        q t (j i) (u i) (by simp) (privateGuards (blocks i)) fresh (by rw [← s.labels] at large ⊢; exact amount.trans (Nat.add_le_add_left large _)) (E I) respects _ cut.1 cut.2
      have step : (m:ℝ)*(E (insert i I)).card≤(2^67*(r:ℝ))*(E I).card := by
        apply le_trans _ (price.trans_eq (by push_cast; ring))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Nat.cast_le.mpr; apply card_le_card; intro w hw
        have mem : ∀ a∈insert i I, possibleMobile q t (blocks a) (j a) (u a) h r (T) w := (mem_filter.mp hw).2
        apply mem_filter.mpr
        exact ⟨mem_filter.mpr ⟨mem_univ _,fun l hl => mem l (mem_insert_of_mem hl)⟩,mem i (mem_insert_self ..)⟩
      rw [card_insert_of_notMem absent,pow_succ,pow_succ]
      calc
        _ = (m:ℝ)^I.card*(m*(E (insert i I)).card) := by ring
        _ ≤ (m:ℝ)^I.card*((2^67*(r:ℝ))*(E I).card) := by gcongr
        _ = (2^67*(r:ℝ))*((m:ℝ)^I.card*(E I).card) := by ring
        _ ≤ (2^67*(r:ℝ))*((2^67*(r:ℝ))^I.card*Fintype.card Ω) := by gcongr
        _ = _ := by ring
  have final : E univ=all := by ext; simp [E,all]
  simpa only [card_univ,Fintype.card_fin,final] using cap univ

end Round4.AffineBlocks
