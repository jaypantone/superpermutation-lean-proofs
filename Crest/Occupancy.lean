import Crest.Transfer

/-! Several possible slots in one time window are harmless. We only
need to exclude unusually high concentrations of scaled coordinates. -/
namespace Crest
open Finset Real Round4.Catalogue
attribute [local instance 10] Classical.propDecidable

variable {n M r d : ℕ} [NeZero M]

noncomputable def broad (r : ℕ) := r+r*root r
noncomputable def spread (r : ℕ) := 2^68*broad r

private theorem budget_one : Real.exp 1 ≤ 4 := by
  have b := Real.add_one_le_exp (-(1/2):ℝ)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at b
  have p := Real.exp_pos ((1/2):ℝ)
  rw [show (1:ℝ)=1/2+1/2 by norm_num,Real.exp_add]
  nlinarith

private theorem size_weight (hr : 4096≤r) (stage : 2^120*r^3≤M) :
    r*(root r*(2*spread r+1))≤M := by
  have s1 := (root_bounds (by omega : 1≤r)).1
  have sq : root r * root r ≤ 4*r := by
    have top := (root_bounds (by omega : 1≤r)).2.2
    have sq := pow_le_pow_left₀ (by positivity) top 2
    rw [mul_pow,sq_sqrt (by positivity)] at sq
    exact_mod_cast (show (root r:ℝ) * root r ≤ 4*r by linarith)
  have s : root r ≤ 4*r := by nlinarith
  have g : root r*r ≤ 4*r^2 :=
    (Nat.mul_le_mul_right r s).trans_eq (by ring)
  have j : root r*(r*root r) ≤ 4*r^2 := by
    rw [mul_left_comm]; exact (Nat.mul_le_mul_left r sq).trans_eq (by ring)
  have small : root r ≤ 4*r^2 := s.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have a : root r*(2*spread r+1) ≤ 2^120*r^2 := by
    rw [spread,broad]
    linarith only [g,j,small,show 0≤r^2 by omega]
  exact (Nat.mul_le_mul_left r a).trans ((by ring : r*(2^120*r^2)=2^120*r^3).le.trans stage)

theorem occupancy (hr : 4096≤r) (dn : n≤r) (stage : 2^120*r^3≤M)
    (U : Finset (ZMod M)) (size : U.card≤2*spread r+1) :
    let B := (univ : Finset (Fin n → ZMod M)).filter fun f => 64≤(univ.filter fun i => f i∈U).card
    r^32*B.card ≤ 4*M^n := by
  classical
  intro B
  let S := root r
  have pos : 1≤S := (root_bounds (by omega : 1≤r)).1
  have rr : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have small : r*(S*U.card) ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S size)).trans (size_weight hr stage)
  let w (a : ZMod M) : ℝ := if a∈U then S else (1:ℝ)
  have nw (a) : 0≤w a := by unfold w; split <;> positivity
  have value : ∑ a : ZMod M,w a ≤ (M:ℝ)*Real.exp (1/r) := by
    have h : (S:ℝ)*U.card ≤ (M:ℝ)/r := by
      rw [le_div_iff₀ rr,mul_comm]
      exact_mod_cast small
    calc
      _ ≤ ∑ a : ZMod M, ((if a∈U then (S:ℝ) else 0) + 1) := by
        apply sum_le_sum; intro i _
        unfold w; split <;> simp
      _ = U.card*(S:ℝ)+M := by rw [sum_add_distrib,←sum_filter]; simp
      _ ≤ (M:ℝ)*(1/r+1) := by linarith [show (M:ℝ) * (1/r) = (M:ℝ)/r by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  have income (f : Fin n → ZMod M) (hf : f∈B) :
      (r:ℝ)^32 ≤ ∏ i, w (f i) := by
    let W := univ.filter fun i => f i∈U
    have m : 64≤W.card := (mem_filter.mp hf).2
    have z : r^32 ≤ S^W.card := calc
      _ ≤ (S^2)^32 := Nat.pow_le_pow_left (root_bounds (by omega : 1≤r)).2.1 _
      _ = S^64 := by rw [←pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right pos m
    rw [show ∏ i, w (f i) = (S:ℝ)^W.card by
      unfold w; rw [←prod_filter,prod_const]]
    exact_mod_cast z
  have power := pow_le_pow_left₀ (sum_nonneg (fun i _ => nw i)) value n
  have total := Fintype.prod_sum (κ:=fun _ : Fin n => ZMod M) (fun _ i => w i)
  rw [prod_const,card_univ,Fintype.card_fin] at total
  rw [total,mul_pow,←Real.exp_nat_mul] at power
  have cap : (n:ℝ)*(1/r)≤1 := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ rr,one_mul]; exact_mod_cast dn
  have endp : (r:ℝ)^32*B.card≤4*(M:ℝ)^n := calc
    _ = ∑ _f∈B, (r:ℝ)^32 := by simp [mul_comm]
    _ ≤ ∑ f∈B, ∏ i,w (f i) := sum_le_sum income
    _ ≤ ∑ f : Fin n → ZMod M, ∏ i,w (f i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => prod_nonneg fun i _ => nw _
    _ ≤ _ := power
    _ ≤ _ := by rw [mul_comm (4:ℝ)]; exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr cap).trans budget_one) (by positivity)
  exact_mod_cast endp

def Full (r : ℕ) (q : Shape (d+1) M) (a : ZMod M) :=
  ∀ c : ZMod M, (univ.filter fun i => a*(q i).val-c ∈ signedBox M (spread r)).card ≤ 64

def Mild (r : ℕ) (q : Shape (d+1) M) : Prop :=
  Full r q 1 ∧ Full r q (-((d+1:ℕ):ZMod M))

theorem few_full_failures (hr : 4096≤r) (dr : d+3=r) (short : M≤r^4)
    (stage : 2^120*r^3≤M)
    (A : Finset (Shape (d+1) M)) (order : ∀ q∈A, StrictMono q ∧ q 0=0)
    (full : M^d ≤ 112 * (d+1).factorial * A.card)
    (a : ZMod M) (unit : IsUnit a) :
    r^20 * (A.filter fun q => ¬Full r q a).card ≤ A.card := by
  classical
  let U (c : ZMod M) := univ.filter fun x => a*x-c ∈ signedBox M (spread r)
  have size (c) : (U c).card ≤ 2*spread r+1 := by
    refine le_trans (b := (signedBox M (spread r)).card) ?_ (signedBox_card _)
    apply card_le_card_of_injOn (fun x => a*x-c) (fun x hx => (mem_filter.mp hx).2)
    exact fun x _ y _ eq => unit.mul_left_cancel (sub_left_inj.mp eq)
  let B (c : ZMod M) := (univ : Finset (Fin (d+1) → ZMod M)).filter fun f =>
    64≤(univ.filter fun i => f i ∈ U c).card
  apply transfer hr short A order full (filter_subset ..) (univ.biUnion B)
  · intro q hq perm
    have no := (mem_filter.mp hq).2
    unfold Full at no; push Not at no
    obtain ⟨c,h⟩ := no
    refine mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have e : (univ.filter fun i => a*(q i).val-c ∈ signedBox M (spread r)).card =
        (if a*(q 0).val-c ∈ signedBox M (spread r) then 1 else 0) +
        (univ.filter fun i => readout q perm i ∈ U c).card := by
      simp only [card_filter,U,mem_filter,mem_univ,true_and,readout]
      rw [Fin.sum_univ_succ]
      congr 1
      exact (Equiv.sum_comp perm (fun i => if a*(q i.succ).val-c∈signedBox M (spread r) then (1:ℕ) else 0)).symm
    rw [e] at h; split at h <;> omega
  · calc
      _ ≤ r^32*∑ c, (B c).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ c, r^32*(B c).card := mul_sum ..
      _ ≤ ∑ _c : ZMod M, 4*M^(d+1) := sum_le_sum fun c _ => occupancy hr (by omega) stage (U c) (size c)
      _ = 4*M*M^(d+1) := by rw [sum_const,card_univ,ZMod.card,smul_eq_mul]; ring
end Crest
