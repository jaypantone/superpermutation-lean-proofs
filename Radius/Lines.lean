import Radius.Tints
import Radius.Independent
import Round4.SixteenBlocks

variable [Wave.Plan]

/-! Charge a foreign line to an offset only if it both passes the local
mobile test and has a tint compatible with one of the eligible times.
The second condition is imposed after the private guards have been fixed. -/
namespace Radius
set_option maxRecDepth 4096

private theorem join_powers (m r W z N : ℕ) :
    2*m*(2*r*(W*(spanCount*r))^Wave.depth)*(z^Wave.depth*N) = m*(4*r*(W*(spanCount*r)*z)^Wave.depth*N) := by
  rw [mul_pow (W*(spanCount*r)) z]
  ring
open Finset Round4 Round4.Catalogue Round4.AffineBlocks Round4.GuardPatterns Round4.GuardSampling
open Round4.RendererRanks Round4.PeriodicRepair

variable {K Θ : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype Θ]
variable {M m d r h J : ℕ} [NeZero M] [NeZero r]
variable {x : Fin (d+3) ≃ Option K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

noncomputable def menu (r h : ℕ) [NeZero r] (q : Shape (d+1) M) (t : ZMod M)
    (base : ZMod r) (role : Neighbour x a → Option ℕ) (slot : Fin (d+2) → ℕ)
    (w : Guards x a ↪ Sites M) (b : Neighbour x a) (j u : Fin (d+2)) : Finset (ZMod r) :=
  options r h q t base (role b,slot j) j u (fun i => site w (privateGuards b i))

def relevant (r h : ℕ) [NeZero r] (q : Shape (d+1) M) (t : ZMod M)
    (base : ZMod r) (role : Neighbour x a → Option ℕ) (slot : Fin (d+2) → ℕ)
    (w : Guards x a ↪ Sites M) (z : Neighbour x a → ZMod r) (b : Neighbour x a) : Prop :=
  ∃ l u, possibleMobile q t b (slotFor slot base (role b) l) u h r (horizon r) w ∧
    z b ∈ menu r h q t base role slot w b (slotFor slot base (role b) l) u

set_option maxHeartbeats 1500000 in
theorem line_product (Θ : Type) [Fintype Θ] (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (big : Wave.floor≤r)
    (wide : (r:ℝ)*(4*r+2*((horizon r:ℕ):ℝ)+Fintype.card (Guards x a)+2)/M≤0.25)
    (ev : Even (d+2)) (div : r∣M) (deep : horizon r+1≤M) (gp : 0<h-1)
    (q : Shape (d+1) M) (raw : RawGeometry r h q) (t : ZMod M)
    (base : ZMod r) (role : Neighbour x a → Option ℕ) (slot : Fin (d+2) → ℕ)
    (blocks : Fin Wave.depth ↪ Neighbour x a) (j u : Fin Wave.depth → Fin (d+2)) :
    let U := Guards x a ↪ Sites M
    let V := Neighbour x a → Θ × ZMod r
    let E := (univ : Finset (U×V)).filter fun w =>
      (∀ i, possibleMobile q t (blocks i) (j i) (u i) h r (horizon r) w.1) ∧
      ∀ i, (w.2 (blocks i)).2 ∈ menu r h q t base role slot w.1 (blocks i) (j i) (u i)
    m^Wave.depth*E.card ≤ (2^67*(Wave.reach*90112))^Wave.depth*Fintype.card (U×V) := by
  classical
  intro U V E
  have hr := Wave.giant big
  let ok (w : U) := ∀ i, possibleMobile q t (blocks i) (j i) (u i) h r (horizon r) w
  let P (w : U) (i) := menu r h q t base role slot w (blocks i) (j i) (u i)
  have opt (w : U) (i) : (P w i).card ≤ (Wave.reach*90112) := by
    apply options_card big ev div deep gp raw
    intro l k e
    apply (privateGuards (blocks i)).injective; apply w.injective; apply Subtype.ext
    apply ZMod.val_injective M; exact congrArg Fin.val e
  refine integrated (P:=2^67) (C:=(Wave.reach*90112)) (m:=m) (Θ := Θ) blocks ok P opt (by rw [ZMod.card]; omega) ?_
  rw [ZMod.card]
  have hfix := joint_fixed s st mp (Wave.dep_cap big) (narrow big) wide q t blocks j u
  change m^Wave.depth*((univ : Finset U).filter ok).card ≤ (2^67*r)^Wave.depth*Fintype.card U
  dsimp only at hfix
  exact_mod_cast hfix

set_option maxHeartbeats 1500000 in
set_option exponentiation.threshold 100000 in
theorem line_budget (Θ : Type) [Fintype Θ] (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (short : M≤2*m) (big : Wave.floor≤r)
    (wide : (r:ℝ)*(4*r+2*((horizon r:ℕ):ℝ)+Fintype.card (Guards x a)+2)/M≤0.25)
    (ev : Even (d+2)) (div : r∣M) (deep : horizon r+1≤M) (gp : 0<h-1)
    (q : Shape (d+1) M) (raw : RawGeometry r h q)
    (role : Neighbour x a → Option ℕ) (slot : Fin (d+2) → ℕ) :
    let U := Guards x a ↪ Sites M
    let V := Neighbour x a → Θ × ZMod r
    let bad := (univ : Finset (U×V)).filter fun w => ∃ t base,
      Wave.depth ≤ (univ.filter (relevant r h q t base role slot w.1 (fun b => (w.2 b).2))).card
    m^Wave.few*bad.card ≤ 4*r*((r*Fintype.card K)*(spanCount*r)*(2^67*(Wave.reach*90112)))^Wave.depth*Fintype.card (U×V) := by
  classical
  intro U V bad
  let F := Fin Wave.depth → Neighbour x a × Fin spanCount × Fin (d+2)
  let I := ZMod M × ZMod r × F
  let Q := (univ : Finset I).filter (fun p => Function.Injective (fun i => (p.2.2 i).1))
  let E (p : I) := (univ : Finset (U×V)).filter fun w =>
    (∀ i, possibleMobile q p.1 (p.2.2 i).1 (slotFor slot p.2.1 (role (p.2.2 i).1) (p.2.2 i).2.1) (p.2.2 i).2.2 h r (horizon r) w.1) ∧
    ∀ i, (w.2 (p.2.2 i).1).2 ∈ menu r h q p.1 p.2.1 role slot w.1 (p.2.2 i).1 (slotFor slot p.2.1 (role (p.2.2 i).1) (p.2.2 i).2.1) (p.2.2 i).2.2
  have cover : bad⊆Q.biUnion E := by
    intro w hw
    obtain ⟨t,base,size⟩ := (mem_filter.mp hw).2
    let hits := univ.filter (relevant r h q t base role slot w.1 (fun b => (w.2 b).2))
    let pick := (Fin.castLEEmb (size.trans_eq (Fintype.card_coe hits).symm)).trans
      (Fintype.equivFin hits).symm.toEmbedding
    have hit (i) : ∃ j u, possibleMobile q t (pick i).val (slotFor slot base (role (pick i).val) j) u h r (horizon r) w.1 ∧
        (w.2 (pick i).val).2 ∈ menu r h q t base role slot w.1 (pick i).val (slotFor slot base (role (pick i).val) j) u :=
      (mem_filter.mp (pick i).property).2
    choose j u ok eligible using hit
    exact mem_biUnion.mpr ⟨(t,base,fun i => ((pick i).val,j i,u i)),
      mem_filter.mpr ⟨mem_univ _,Subtype.val_injective.comp pick.injective⟩,mem_filter.mpr ⟨mem_univ _,ok,eligible⟩⟩
  have each (p) (hp : p∈Q) : m^Wave.depth*(E p).card ≤ (2^67*(Wave.reach*90112))^Wave.depth*Fintype.card (U×V) :=
    line_product Θ s st mp big wide ev div deep gp q raw p.1 p.2.1 role slot
      ⟨_,(mem_filter.mp hp).2⟩ (fun i => (slotFor slot p.2.1 (role (p.2.2 i).1) (p.2.2 i).2.1)) (fun i => (p.2.2 i).2.2)
  let W := r*Fintype.card K
  have tuples : Q.card≤(2*m)*((2*r)*(W*(spanCount*r))^Wave.depth) := by
    apply (card_filter_le ..).trans
    simp only [I,F,card_univ,Fintype.card_prod,Fintype.card_option,ZMod.card,Fintype.card_fun,Fintype.card_fin]
    apply Nat.mul_le_mul short; apply Nat.mul_le_mul (by omega)
    apply Nat.pow_le_pow_left; apply Nat.mul_le_mul
    · simpa only [W,s.labels] using neighbour_count x a
    · have dr := s.labels; exact Nat.mul_le_mul le_rfl (by omega)
  have sum : m^Wave.depth*bad.card≤(2*m)*((2*r)*(W*(spanCount*r))^Wave.depth)*((2^67*(Wave.reach*90112))^Wave.depth*Fintype.card (U×V)) := by
    calc
      _ ≤ m^Wave.depth*∑ p∈Q, (E p).card := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ ≤ ∑ _p∈Q, ((2^67*(Wave.reach*90112))^Wave.depth*Fintype.card (U×V)) := by rw [mul_sum]; exact sum_le_sum each
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ tuples
  apply Nat.le_of_mul_le_mul_left _ mp
  calc
    _ = m^Wave.depth*bad.card := by rw [←mul_assoc,←pow_succ']
    _ ≤ _ := sum
    _ = _ := by
      change 2*m*(2*r*(W*(spanCount*r))^Wave.depth)*((2^67*(Wave.reach*90112))^Wave.depth*Fintype.card (U×V)) =
        m*(4*r*(W*(spanCount*r)*(2^67*(Wave.reach*90112)))^Wave.depth*Fintype.card (U×V))
      exact join_powers m r W (2^67*(Wave.reach*90112)) _

end Radius
