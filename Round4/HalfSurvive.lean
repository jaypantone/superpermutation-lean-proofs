import Round4.DeletionConstants
import Round4.StationaryFlags

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardPatterns Round4.RendererRanks Round4.GuardSampling Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ]
variable {M m n R d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

private theorem fraction {m a N : Nat} (p : Nat) (mp : 0<m) (price target : ℝ)
    (bound : (m:ℝ)^p*a≤price*N) (small : price≤target*(m:ℝ)^p) :
    (a:ℝ)≤target*N := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(m:ℝ)^p)).mp
  calc
    _ ≤ price*N := bound
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right small (show 0≤(N:ℝ) by positivity)]

/-- The four deletion events are combined by union on one guard and
foreign-catalogue product. The two window deletions use the original
guard draw. The pad deletion may depend on both coordinates. -/
private theorem joint_survivors {U V : Type} [Fintype U] [Fintype V] (A B C : Finset U) (D : Finset (U×V))
    (first : (A.card:ℝ)≤0.47*Fintype.card U) (second : (B.card:ℝ)≤0.005*Fintype.card U)
    (third : (C.card:ℝ)≤0.005*Fintype.card U) (last : (D.card:ℝ)≤0.005*Fintype.card (U×V)) :
    Fintype.card (U×V)≤2*((univ.filter (fun w : U×V => w.1∉A ∧ w.1∉B ∧ w.1∉C ∧ w∉D)).card) := by
  classical
  let E := A∪B∪C
  let bad := E ×ˢ (univ : Finset V) ∪ D
  have combined : (E.card:ℝ)≤0.48*Fintype.card U := by
    have bc := card_union_le (A∪B) C; have ab := card_union_le A B
    have b : ((A∪B∪C).card:ℝ)≤((A∪B).card:ℝ)+C.card := by exact_mod_cast bc
    have a : ((A∪B).card:ℝ)≤(A.card:ℝ)+B.card := by exact_mod_cast ab
    dsimp [E]; linarith
  have unionBound : (bad.card:ℝ)≤0.485*Fintype.card (U×V) := by
    have count := card_union_le (E ×ˢ (univ : Finset V)) D
    rw [card_product,card_univ] at count; rw [Fintype.card_prod] at last ⊢; push_cast at last ⊢
    have cap : (bad.card:ℝ)≤E.card*Fintype.card V+(D.card:ℝ) := by exact_mod_cast count
    nlinarith only [cap,last,mul_le_mul_of_nonneg_right combined (show 0≤(Fintype.card V:ℝ) by positivity)]
  have eq : (univ.filter (fun w : U×V => w.1∉A ∧ w.1∉B ∧ w.1∉C ∧ w∉D))=univ\bad := by
    ext w; simp [bad,E]
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ]
  have half : 2*bad.card≤Fintype.card (U×V) := by
    exact_mod_cast (show 2*(bad.card:ℝ)≤Fintype.card (U×V) by linarith [show 0≤(Fintype.card (U×V):ℝ) by positivity])
  omega

set_option maxHeartbeats 1000000 in
/-- On at least half of all named backgrounds and independent foreign
catalogues, every guard-only collision is absent and the exact flags
simultaneously satisfy both hypotheses of the periodic repair. -/
theorem half_survive {x : Fin (d+3) ↪ K} {a : Line K} (embed : Point (d+3) K ↪ α)
    (s : SampleScale r M d h J) (st : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (many : d+1≤Fintype.card (Guards x a)) (short : M≤2*m)
    (overhead : (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009)
    (wide : (r:ℝ)*(4*r+2*(6500*r)+Fintype.card (Guards x a)+2)/M≤0.25)
    (room : (d+2)^4≤m) (deep : 1000000000000*r^6≤M)
    (rR : r≤R) (Rmin : 18377≤R) (stage : Round4.Rate.scale^2*R^13≤n^2)
    (remain : n*(R-1)≤m*R) (width : Fintype.card K≤12*2^20*R^2)
    (q : Shape (d+1) M) (raw : RawGeometry r h q) (stock : Finset (Shape (d+1) M))
    (cat : Θ → Finset (Shape (d+1) M)) (subset : ∀ θ, cat θ⊆stock)
    (geom : ∀ v∈stock, GapShape (h-1) v) (gp : 0<h-1) (size : 2*(d+2)<M)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) :
    let U := Guards x a ↪ Sites M
    let Ω := U × (Neighbour x a → Θ)
    let flags (w : Ω) := stationaryFlags embed q r h role slot w.1 (fun b => cat (w.2 b))
    let good := (univ : Finset Ω).filter (fun w => ¬GuardOnlyHit x a embed r h w.1 ∧
      100*r*(forbiddenCuts (flags w) 393).card≤M ∧ WindowCover (flags w) (6500*r) (32*r) 195)
    Fintype.card Ω≤2*good.card := by
  classical
  intro U Ω flags good
  let V := Neighbour x a → Θ
  let T := 6500*r
  let A := (univ : Finset U).filter (GuardOnlyHit x a embed r h)
  let choices (w : U) (b : Neighbour x a) t := univ.filter (StationaryWindowHit x a b embed q r h T t w)
  let B := (univ : Finset U).filter (fun w => ∃ b t, 13<(choices w b t).card)
  let blocks (w : U) (t : ZMod M) := univ.filter (fun b => ∃ j u, possibleMobile q t b j u h r T w)
  let C := (univ : Finset U).filter (fun w => ∃ t, 16≤(blocks w t).card)
  let D := (univ : Finset Ω).filter (fun w => M<100*r*(forbiddenCuts (flags w) 393).card)
  obtain ⟨cA,cB,cC,cD⟩ := deletion_constants s.roles rR Rmin stage remain width
  have first := guard_only_collision_budget s x a embed many st mp overhead
  have aBound : (A.card:ℝ)≤0.47*Fintype.card U :=
    fraction 1 mp _ _ (by simpa only [pow_one] using first) (by simpa only [pow_one] using cA)
  have scales := window_scales s.roles
  have second := window_collision_budget (h := h) x a embed q st mp short s.roles s.labels scales.1
  have bInt : m^4*B.card≤2*(r*Fintype.card K)*(16*r^3*(112*r*⌈Real.sqrt (r:ℝ)⌉₊))^5*Fintype.card U := second
  have bBound : (B.card:ℝ)≤0.005*Fintype.card U := by
    apply fraction 4 mp ((2*(r*Fintype.card K)*(16*r^3*(112*r*⌈Real.sqrt (r:ℝ)⌉₊))^5:Nat):ℝ) _ (by exact_mod_cast bInt)
    calc
      _ = ((r:ℝ)*Fintype.card K)*(2*(16*(r:ℝ)^3*(112*r*⌈Real.sqrt (r:ℝ)⌉₊))^5) := by push_cast; ring
      _ ≤ ((r:ℝ)*Fintype.card K)*(2^56*(r:ℝ)^22*Real.sqrt r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); exact_mod_cast scales.2.2
      _ ≤ _ := by linarith only [cB]
  have third := many_blocks_budget x a s st mp short wide q
  have cBound : (C.card:ℝ)≤0.005*Fintype.card U := by
    apply fraction 15 mp _ _ third; simpa only [Nat.cast_mul] using cC
  have tiny : (r:ℝ)*(4*r+2*0+Fintype.card (Guards x a)+2)/M≤0.25 := by
    simp only [mul_zero,add_zero]; exact overhead.trans (by norm_num)
  have last := stationary_pad_budget embed s st mp room tiny q raw stock cat subset geom gp size marg role slot
  have dInt : m*D.card≤2^28*(r*Fintype.card K)*r^3*Fintype.card Ω := last
  have dBound : (D.card:ℝ)≤0.005*Fintype.card Ω := by
    apply fraction 1 mp ((2^28*(r*Fintype.card K)*r^3:Nat):ℝ) _ (by rw [pow_one]; exact_mod_cast dInt)
    push_cast; norm_num only [pow_one, Nat.cast_mul, Nat.reducePow, show (2:ℝ)^28=268435456 by norm_num] at cD ⊢
    exact cD
  apply (joint_survivors A B C D aBound bBound cBound dBound).trans
  apply Nat.mul_le_mul_left; apply card_le_card
  intro w yes
  simp only [mem_filter,mem_univ,true_and,A,B,C,D] at yes
  obtain ⟨noA,noB,noC,noD⟩ := yes
  simp only [good,mem_filter,mem_univ,true_and]
  refine ⟨noA,le_of_not_gt noD,?_⟩
  apply stationary_window_cover embed q s.roles s.labels deep
  · intro b t; exact le_of_not_gt (fun many => noB ⟨b,t,many⟩)
  · intro t; by_contra! many; exact noC ⟨t,many⟩

end Round4.AffineBlocks

