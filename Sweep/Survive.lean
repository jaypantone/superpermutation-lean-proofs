import Sweep.Constants
import Crest.Prune
import Crest.Joint
import Sweep.Windows
import Radius.Sparse
import Round4.StageSurvival

variable [Wave.Plan]

/-! Adapted from Pantone, Round4.HalfSurvive. -/
namespace Sweep
open Round4 Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardPatterns Round4.RendererRanks Round4.GuardSampling Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ]
variable {gain M m n R d r h J : Nat} [NeZero M] [NeZero r]
attribute [local instance 10] Classical.propDecidable

private theorem fraction {m a N : Nat} (p : Nat) (mp : 0<m) (price target : ℝ)
    (bound : (m:ℝ)^p*a≤price*N) (small : price≤target*(m:ℝ)^p) :
    (a:ℝ)≤target*N := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(m:ℝ)^p)).mp
  calc
    _ ≤ price*N := bound
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right small (show 0≤(N:ℝ) by positivity)]

/-- The four deletion events are combined by union on one guard and
foreign-catalogue product. All four tests are on the original guard draw. -/
private theorem joint_survivors {U V : Type} [Fintype U] [Fintype V] (A B C : Finset U) (D : Finset (U×V))
    (first : (A.card:ℝ)≤0.05*Fintype.card U) (second : (B.card:ℝ)≤0.005*Fintype.card U)
    (third : (C.card:ℝ)≤0.005*Fintype.card U) (last : (D.card:ℝ)≤0.42*Fintype.card (U×V)) :
    Fintype.card (U×V)≤2*((univ.filter (fun w : U×V => w.1∉A ∧ w.1∉B ∧ w.1∉C ∧ w∉D)).card) := by
  classical
  let E := A∪B∪C
  let bad := E ×ˢ (univ : Finset V) ∪ D
  have combined : (E.card:ℝ)≤0.06*Fintype.card U := by
    have bc := card_union_le (A∪B) C; have ab := card_union_le A B
    have b : ((A∪B∪C).card:ℝ)≤((A∪B).card:ℝ)+C.card := by exact_mod_cast bc
    have a : ((A∪B).card:ℝ)≤(A.card:ℝ)+B.card := by exact_mod_cast ab
    dsimp [E]; linarith
  have unionBound : (bad.card:ℝ)≤0.48*Fintype.card (U×V) := by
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


private theorem rare {p m a N cost : ℕ} (mp : 0<m)
    (bound : m^p*a ≤ cost*N) (low : 200*cost≤m^p) :
    (a:ℝ)≤0.005*N := by
  have b : 200*a ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<m^p by positivity)
    calc
      _ = 200*(m^p*a) := by ring
      _ ≤ 200*(cost*N) := Nat.mul_le_mul_left _ bound
      _ = 200*cost*N := by ring
      _ ≤ m^p*N := Nat.mul_le_mul_right _ low
  have z : 200*(a:ℝ)≤N := by exact_mod_cast b
  linarith

set_option exponentiation.threshold 50000 in
set_option maxHeartbeats 1800000 in
theorem survive {x : Fin (d+3) ≃ Option K} {a : Line K} (embed : Point (d+3) K ↪ α)
    (s : SampleScale r M d h J) (st : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (many : d+1≤Fintype.card (Guards x a)) (short : M≤2*m)
    (overhead : (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009)
    (wide : (r:ℝ)*(4*r+2*(2^60*r)+Fintype.card (Guards x a)+2)/M≤0.25)
    (deep : 2^120*r^2*radial r≤M) (large : floorRoles≤r)
    (stage : Growth r n) (remain : n≤2*m)
    (width : Fintype.card K≤r)
    (ev : Even (d+2)) (div : r ∣ M)
    (q : Shape (d+1) M) (raw : RawGeometry r h q) (safe : Crest.Good r q)
    (cat : Θ × ZMod r → Finset (Shape (d+1) M)) (gp : 0<h-1) (mono : ∀ θ, ∀ v∈cat θ, RawGeometry r h v ∧ Radius.tint r v = θ.2)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (ord : Radius.SlotOrder r slot) :
    let U := Guards x a ↪ Sites M
    let Ω := U × (Neighbour x a → Θ × ZMod r)
    let good := (univ : Finset Ω).filter (fun w =>
      Survives embed q r h role slot w.1 (fun b => cat (w.2 b)))
    Fintype.card Ω≤2*good.card := by
  classical
  intro U Ω good
  let V := Neighbour x a → Θ × ZMod r
  let T := Radius.horizon r
  let A := (univ : Finset U).filter fun w =>
    ∃ b : Neighbour x a, ¬Crest.Steady r q (Crest.positions ((privateGuards b).trans w))
  let H := (univ : Finset Ω).filter fun w => ∃ b, Crest.marked embed q r h w b
  let B := (univ : Finset U).filter fun w => ∃ b : Neighbour x a, ∃ t z,
    Wave.depth^2 < (Radius.alarms r q t z role slot w b).card
  let C := (univ : Finset U).filter fun w => ∃ b : Neighbour x a, ∃ t : ZMod M,
    10 < (Radius.nearPairs T (Radius.placed q t) (fun l => site w (privateGuards b l))).card
  let D := (univ : Finset Ω).filter fun w => ∃ t base,
    Wave.depth ≤ (univ.filter (Radius.relevant r h q t base role slot w.1 (fun b => (w.2 b).2))).card
  have big : Wave.floor ≤ r := large
  have z := Wave.giant big
  have first : r^4*A.card ≤ Fintype.card U := Crest.unsteady q safe.1 s.labels width
  have aBound : (A.card:ℝ)≤0.05*Fintype.card U := by
    have b : 20*A.card ≤ Fintype.card U :=
      le_trans (Nat.mul_le_mul_right _ (le_trans (by omega : 20≤r)
        (by simpa using Nat.pow_le_pow_right (by omega : 0<r) (by decide : 1≤4)))) first
    have p : 20*(A.card:ℝ) ≤ Fintype.card U := by exact_mod_cast b
    linarith only [p]
  have marked := Crest.joint Θ s embed q many st mp overhead width
  have hBound : (H.card:ℝ)≤0.005*Fintype.card Ω :=
    rare (p:=1) (cost:=2^20*r^3*Crest.bits r) mp (by rw [pow_one]; exact marked)
      (by rw [pow_one]; exact guard_price stage remain)
  have second := Radius.one_line_budget x a q s.labels st mp short role slot
  have bBound : (B.card:ℝ)≤0.005*Fintype.card U :=
    rare mp second (one_price stage remain width)
  have room := (Radius.scales big).2.2
  have third := Radius.crossing_budget x a q raw s.labels st mp short
    (by omega : T+1 ≤ 6*(1000000*r)+20)
  have cBound : (C.card:ℝ)≤0.005*Fintype.card U :=
    rare mp third (crossing_price s.roles stage remain width)
  have horizon : Radius.horizon r+1 ≤ M := by
    have aux := radial_stage r M deep
    have sm : r≤r^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<r) (show 1≤3 by decide)
    have hsmall := Radius.horizonSmall big; omega
  have relaxed : (r:ℝ)*(4*r+2*((Radius.horizon r:ℕ):ℝ)+Fintype.card (Guards x a)+2)/M≤0.25 := by
    apply le_trans _ wide
    have rr : (Radius.horizon r:ℝ)≤2^60*r := by exact_mod_cast Radius.narrow big
    gcongr
  have last := Radius.line_budget Θ s st mp short big relaxed ev div horizon gp q raw role slot
  have dBound : (D.card:ℝ)≤0.005*Fintype.card Ω :=
    rare mp last (lines_price s.roles stage remain width)
  have product : ((D∪H).card:ℝ)≤0.42*Fintype.card (U×V) := by
    have upper : ((D∪H).card:ℝ)≤D.card+(H.card:ℝ) := by exact_mod_cast card_union_le D H
    change ((D∪H).card:ℝ)≤0.42*Fintype.card Ω
    linarith only [upper,hBound,dBound,show 0≤(Fintype.card Ω:ℝ) by positivity]
  apply (joint_survivors A B C (D∪H) aBound bBound cBound product).trans
  apply Nat.mul_le_mul_left; apply card_le_card
  intro w yes
  simp only [mem_filter,mem_univ,true_and,A,B,C,D,H,mem_union,not_or] at yes
  obtain ⟨noA,noB,noC,noD,noH⟩ := yes
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro hit
    have ok (b) := not_not.mp (fun h => noA ⟨b,h⟩)
    obtain ⟨b,fire,v,mem,tint⟩ := Crest.explain (T:=T) embed q w.1 (fun b => cat (w.2 b)) ev div gp ok
      (fun b t => le_of_not_gt (fun e => noC ⟨b,t,e⟩)) hit
    rw [(mono _ _ mem).2] at tint
    exact noH ⟨b,fire,tint⟩
  apply Radius.sparse embed q raw safe.2 big s.labels ev div horizon gp role slot _ _
    (fun b => (w.2 b).2) (fun _ => mono _) ord
  · intro b t z; exact le_of_not_gt (fun many => noB ⟨b,t,z,many⟩)
  · intro t base; by_contra! many; exact noD ⟨t,base,many⟩
  · intro b t; exact le_of_not_gt (fun many => noC ⟨b,t,many⟩)

end Sweep
