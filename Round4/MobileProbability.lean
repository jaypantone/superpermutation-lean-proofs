import Round4.ChoiceProbability

namespace Round4.GuardPatterns
open Finset Real Round4.Catalogue Round4.GuardSampling Round4.AffineBlocks
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
variable {M m r d h cutoff T : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def OutsideInvariant (support : Finset S) (E : Finset (S ↪ Sites M)) : Prop :=
  ∀ w∈E, ∀ v : S ↪ Sites M, (∀ z, z∉support → w z=v z) → v∈E

private theorem single_choice (scale : SampleScale r M d h cutoff) (st : M=m+Fintype.card S) (mp : 0<m)
    (wide : (r:ℝ)*(4*r+2*T+Fintype.card S+2)/M≤0.25) (q : Shape (d+1) M) (t : ZMod M) (j : Fin (d+2))
    (c : Choice J) (few : Fintype.card J≤d+2) (names : J ↪ S) (fresh : Finset J)
    (many : r≤fresh.card+allowanceLoss r) (base : Finset (S ↪ Sites M)) (fixed : OutsideInvariant (fresh.map names) base) :
    let E := base.filter (fun w => LocalHit q (fun l => site w (names l)) j c t h r T)
    (m:ℝ)*E.card ≤ (2*(testerRadius d T (timeCoeff (d+2) c):ℝ)+1)/r*base.card := by
  classical
  let s := d-(allowanceLoss r+1)
  let privateSet := fresh \ (insert c.mobile c.mark.toFinset)
  have two : (insert c.mobile c.mark.toFinset).card≤2 := (card_insert_le ..).trans (by cases hz : c.mark <;> simp)
  have size : s+1≤privateSet.card := by
    have dr := scale.labels; have hr := scale.roles
    have al := lossHalf hr
    have parts := card_sdiff_add_card_inter fresh (insert c.mobile c.mark.toFinset)
    have loss := (card_le_card (inter_subset_right (s₁ := fresh) (s₂ := insert c.mobile c.mark.toFinset))).trans two
    dsimp [s,privateSet]; omega
  let sel := (Fin.castLEEmb (size.trans_eq (Fintype.card_coe privateSet).symm)).trans
    ((Fintype.equivFin privateSet).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have mem (i : Fin (s+1)) : sel i∈privateSet := ((Fintype.equivFin privateSet).symm _).property
  have clean (i) : sel i≠c.mobile ∧ c.mark≠some (sel i) := by
    have out := (mem_sdiff.mp (mem i)).2
    exact ⟨fun eq => out (mem_insert.mpr (Or.inl eq)),fun eq => out (mem_insert.mpr (Or.inr (by simp [eq])))⟩
  let f := sel.trans names
  let U := Set.range f
  let O := (Uᶜ : Set S)
  let part : O ⊕ Fin (s+1) ≃ S := ((Equiv.sumComm ..).trans
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl O))).trans (Equiv.Set.sumCompl U)
  apply choice_probability scale st mp (s := s) (by dsimp [s]; omega) wide q t j c few names sel part
    (fun _ => rfl) clean base
  intro w hw v same
  apply fixed w hw v; intro z outside
  have free : z∉U := by
    rintro ⟨i,rfl⟩; exact outside (mem_map.mpr ⟨sel i,(mem_sdiff.mp (mem i)).1,rfl⟩)
  exact same ⟨z,free⟩

/-- Summing over private marks costs at most r ordinary sides and one
shared-mark side. Both costs come from the same conditional guard law. -/
theorem mobile_probability (scale : SampleScale r M d h cutoff) (st : M=m+Fintype.card S) (mp : 0<m)
    (wide : (r:ℝ)*(4*r+2*T+Fintype.card S+2)/M≤0.25) (q : Shape (d+1) M) (t : ZMod M) (j : Fin (d+2))
    (mobile : J) (few : Fintype.card J≤d+2) (names : J ↪ S) (fresh : Finset J)
    (many : r≤fresh.card+allowanceLoss r) (base : Finset (S ↪ Sites M)) (fixed : OutsideInvariant (fresh.map names) base)
    (factor : Nat) (ordCost : 2*testerRadius d T 1+1≤factor*r)
    (markCost : 2*testerRadius d T (1-((d+2:Nat):ℤ))+1≤factor*r^2) :
    let E := base.filter (fun w => ∃ c : Choice J, c.mobile=mobile ∧ LocalHit q (fun l => site w (names l)) j c t h r T)
    (m:ℝ)*E.card ≤ (2*factor*(r:ℝ))*base.card := by
  classical
  intro E
  let Cs := (univ : Finset (Choice J)).filter (fun c => c.mobile=mobile)
  let H (c : Choice J) := base.filter (fun w => LocalHit q (fun l => site w (names l)) j c t h r T)
  have cover : E⊆Cs.biUnion H := by
    intro w hw; obtain ⟨inBase,c,mob,ok⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,mob⟩,mem_filter.mpr ⟨inBase,ok⟩⟩
  let cost (o : Option J) : ℝ := if o=none then factor*(r:ℝ) else factor
  have rp : (0:ℝ)<r := by have := scale.roles; exact_mod_cast (show 0<r by omega)
  have each (c : Choice J) : (m:ℝ)*(H c).card≤cost c.mark*base.card := by
    apply (single_choice scale st mp wide q t j c few names fresh many base fixed).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ rp]; dsimp only [timeCoeff,cost]; by_cases hc : c.mark=none
    · simp only [ite_eq_left hc]; rw [mul_assoc,← sq]; exact_mod_cast markCost
    · simp only [ite_eq_right hc]; exact_mod_cast ordCost
  have inj : Set.InjOn (fun c : Choice J => c.mark) (Cs : Set (Choice J)) := by
    intro c hc b hb eq
    have a := (mem_filter.mp hc).2; have v := (mem_filter.mp hb).2
    cases c; cases b; simp_all
  have sumCost : ∑ c∈Cs, cost c.mark ≤ 2*factor*(r:ℝ) := by
    rw [← sum_image inj]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by dsimp [cost]; split_ifs <;> positivity))
    rw [Fintype.sum_option]; simp only [cost,ite_true,Option.some_ne_none,ite_false,sum_const,card_univ,nsmul_eq_mul]
    have cap : (Fintype.card J:ℝ)≤r := by have := scale.labels; exact_mod_cast (show Fintype.card J≤r by omega)
    nlinarith [mul_le_mul_of_nonneg_right cap (show 0≤(factor:ℝ) by positivity)]
  have count := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ (m:ℝ)*(∑ c∈Cs, ((H c).card:ℝ)) := by gcongr; exact_mod_cast count
    _ ≤ ∑ c∈Cs, cost c.mark*base.card := by rw [mul_sum]; exact sum_le_sum (fun c _ => each c)
    _ ≤ _ := by rw [← sum_mul]; gcongr

/-- The side lengths after integrating one tester stay within the
published budgets both for a single batch and the longer repair window. -/
theorem tester_costs (rk : d+3=r) (hr : 4096≤r) :
    (∀ T≤2*r+1, 2*testerRadius d T 1+1≤256*r ∧
      2*testerRadius d T (1-((d+2:Nat):ℤ))+1≤256*r^2) ∧
    (∀ T≤2^60*r, 2*testerRadius d T 1+1≤2^66*r ∧
      2*testerRadius d T (1-((d+2:Nat):ℤ))+1≤2^66*r^2) := by
  have val : (1-((d+2:Nat):ℤ)).natAbs=d+1 := by omega
  simp only [testerRadius,nativeRadius,Int.natAbs_one,val,one_mul]
  constructor <;> intro T upper <;> constructor <;>
    nlinarith [Nat.mul_le_mul_left (d+1) upper, Nat.mul_self_le_mul_self (show d+1≤r by omega)]

end Round4.GuardPatterns
