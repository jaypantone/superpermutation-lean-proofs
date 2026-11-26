import Round4.LinearAtoms
import Round4.TruncationMass
import Mathlib.Data.Fintype.CardEmbedding

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue
variable {M s : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- The available guard sites are fixed after conditioning outside these
s ordinary guards and a private unit tester. -/
def privateSites {A : Finset (ZMod M)} (w : Fin (s+1) ↪ A) (i : Fin s) : ZMod M := (w i.castSucc).val

noncomputable def screened (A arc : Finset (ZMod M)) (B : Nat) (offset : (Fin s → ZMod M) → ZMod M) :
    Finset (Fin (s+1) ↪ A) :=
  univ.filter fun w => (∀ i, privateSites w i ∉ arc) ∧
    (w (Fin.last s)).val+offset (privateSites w) ∈ signedBox M B

omit [NeZero M] in
/-- Exposing the tester last gives the numerator directly: the remaining
guards form an injection avoiding the projected arc, and at most 2B+1
scalar values can complete it. -/
theorem screened_count (A arc : Finset (ZMod M)) (B : Nat) (offset : (Fin s → ZMod M) → ZMod M) :
    (screened A arc B offset).card ≤ (2*B+1)*(A\arc).card.descFactorial s := by
  classical
  let E := screened A arc B offset
  let rest (w : E) : Fin s ↪ (A\arc : Finset (ZMod M)) :=
    ⟨fun i => ⟨privateSites w.val i,mem_sdiff.mpr ⟨(w.val i.castSucc).property,(mem_filter.mp w.property).2.1 i⟩⟩,
      fun i j eq => Fin.castSucc_injective _ (w.val.injective (Subtype.ext (congrArg (fun z : (A\arc : Finset _) => z.val) eq)))⟩
  let scalar (w : E) : signedBox M B :=
    ⟨(w.val (Fin.last s)).val+offset (privateSites w.val),(mem_filter.mp w.property).2.2⟩
  let enc (w : E) := (scalar w,rest w)
  have inj : Function.Injective enc := by
    intro a b eq
    have rs : rest a=rest b := congrArg Prod.snd eq
    have sites : privateSites a.val = privateSites b.val := by
      funext i; exact congrArg (fun w : Fin s ↪ (A\arc : Finset _) => (w i).val) rs
    have sc : (a.val (Fin.last s)).val+offset (privateSites a.val) =
        (b.val (Fin.last s)).val+offset (privateSites b.val) := congrArg (fun z => z.1.val) eq
    rw [sites] at sc
    apply Subtype.ext; ext i
    exact Fin.lastCases (add_right_cancel sc) (fun j => congrFun sites j) i
  have cap := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (signedBox_card B))

/-- Without-replacement avoidance is bounded by sampling with replacement,
including the case when the permitted sites run out. -/
theorem falling_avoidance (N K s : Nat) (kn : K≤N) :
    N^s*K.descFactorial s ≤ K^s*N.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have step : N*(K-s) ≤ K*(N-s) := by
      by_cases fit : s≤K
      · have k := Nat.sub_add_cancel fit; have n := Nat.sub_add_cancel (fit.trans kn)
        nlinarith [Nat.mul_le_mul_right s kn]
      · rw [Nat.sub_eq_zero_of_le (by omega : K≤s),Nat.mul_zero]; omega
    calc
      N^(s+1)*K.descFactorial (s+1) = (N^s*K.descFactorial s)*(N*(K-s)) := by rw [pow_succ,Nat.descFactorial_succ]; ring
      _ ≤ (K^s*N.descFactorial s)*(K*(N-s)) := Nat.mul_le_mul ih step
      _ = _ := by rw [pow_succ,Nat.descFactorial_succ]; ring

/-- A conditional scalar-and-empty-arc bound on actual injective guards,
uniform in the tester offset (which may use every other private site). -/
theorem screened_guard_loss (A arc : Finset (ZMod M)) (B : Nat) (offset : (Fin s → ZMod M) → ZMod M)
    (room : s<A.card) :
    ((A.card-s:Nat):ℝ)*(screened A arc B offset).card ≤
      (2*(B:ℝ)+1) * exp (-(s:ℝ)*((A∩arc).card:ℝ)/M) *
        Fintype.card (Fin (s+1) ↪ A) := by
  let N := A.card
  let K := (A\arc).card
  let c := (A∩arc).card
  have sum : K+c=N := card_sdiff_add_card_inter A arc
  have kn : K≤N := by omega
  have kc : (K:ℝ)+(c:ℝ)=N := by exact_mod_cast sum
  have full (k : Nat) : Fintype.card (Fin k ↪ A) = N.descFactorial k := by simp [Fintype.card_embedding_eq,N]
  have NM : N≤M := by simpa [N,ZMod.card] using card_le_univ A
  have Np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by dsimp [N]; omega)
  have pos : 0<(N:ℝ)^s := by positivity
  have ratio : (K:ℝ)/N ≤ exp (-((c:ℝ)/M)) := by
    have cm : (c:ℝ)/M ≤ (c:ℝ)/N := div_le_div_of_nonneg_left (by positivity) Np (by exact_mod_cast NM)
    have left : (K:ℝ)/N = 1-(c:ℝ)/N := by field_simp; linarith
    rw [left]; nlinarith [add_one_le_exp (-((c:ℝ)/M))]
  have power := pow_le_pow_left₀ (by positivity) ratio s
  rw [div_pow,← exp_nat_mul,div_le_iff₀ pos] at power
  have fl : (N:ℝ)^s*(K.descFactorial s:ℝ) ≤ (K:ℝ)^s*(N.descFactorial s:ℝ) := by exact_mod_cast falling_avoidance N K s kn
  have hazard : (K.descFactorial s:ℝ) ≤ exp (-(s:ℝ)*(c:ℝ)/M)*(N.descFactorial s:ℝ) := by
    apply (mul_le_mul_iff_right₀ pos).mp
    calc
      (N:ℝ)^s*(K.descFactorial s:ℝ) ≤ (K:ℝ)^s*(N.descFactorial s:ℝ) := fl
      _ ≤ (exp ((s:ℝ)*-((c:ℝ)/M))*(N:ℝ)^s)*(N.descFactorial s:ℝ) := by gcongr
      _ = _ := by rw [show (s:ℝ)*-((c:ℝ)/M) = -(s:ℝ)*c/M by ring]; ring
  have natCap := screened_count A arc B offset
  have cap : ((screened A arc B offset).card:ℝ) ≤ (2*(B:ℝ)+1)*(K.descFactorial s:ℝ) := by exact_mod_cast natCap
  rw [full,Nat.descFactorial_succ,Nat.cast_mul]
  change ((N-s:Nat):ℝ)*_ ≤ (2*(B:ℝ)+1)*exp (-(s:ℝ)*(c:ℝ)/M)*_
  calc
    _ ≤ ((N-s:Nat):ℝ)*((2*(B:ℝ)+1)*(exp (-(s:ℝ)*c/M)*(N.descFactorial s:ℝ))) := by gcongr; exact cap.trans (by gcongr)
    _ = _ := by ring

end Round4.GuardSampling
