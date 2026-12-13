import Triad.Success

/-! Root density. Requiring the residue costs a factor comparable
to the number of track letters, regardless of any mask. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Gap
namespace Played
variable {α Z : Type} {g k : ℕ} (J : Played α g k Z)
  {W : Gaps α g} {L M : Mask g} {δ a : ℝ} {r : ℤ} {s : Local α g}

def Cheap (J : Played α g k Z) (s : Local α g) (C : ℝ) :=
  ∀ b, (k:ℝ)*J.constants.prob (fun z => (J.guides (J.residue s) b z).launch s)≤C

def givenResidue (s : Local α g) (r : ℤ) :=
  ((Lottery.all Bits).both J.constants).prob (fun v => (J.guides r v.1 v.2).launch s)

variable {C : ℝ}

theorem cheap (h : J.Cheap s C) (r : ℤ) :
    (k:ℝ)*J.givenResidue s r ≤ C*flag (r=J.residue s) := by
  by_cases e : r=J.residue s
  · subst r
    rw [flag,ite_eq_left rfl,mul_one]
    change (k:ℝ)*(Lottery.all Bits).avg (fun b =>
      J.constants.prob (fun z => (J.guides (J.residue s) b z).launch s))≤C
    rw [←Lottery.mul]
    exact (Lottery.all Bits).le h
  have z : J.givenResidue s r=0 := by
    have no (v : Bits×Z) : ¬ (J.guides r v.1 v.2).launch s := fun l => e (J.only_residue l).symm
    simp only [givenResidue,Lottery.prob,flag,ite_eq_right (no _),Lottery.const]
  simp [z,flag,e]

theorem start (h : J.Cheap s C) {A : ℕ} (e : (A:ℤ)≤J.rule.lab.size) :
    (k:ℝ)*A*J.deal.initial s≤C := by
  let p := Lottery.uniform J.rule.residues (Rule.room J.size)
  have v : (k:ℝ)*J.deal.initial s≤C*(1/(J.rule.residues.card:ℝ)) := by
    have t := p.mono (J.cheap h)
    rw [p.mul,p.mul] at t
    rw [←J.residue_prob s]
    exact t
  have t : A≤J.rule.residues.card := by
    have r := Rule.card J.size
    unfold Labels.modulus at r; omega
  have pz : (0:ℝ)<J.rule.residues.card := by exact_mod_cast card_pos.mpr (Rule.room J.size)
  have z : 0≤J.deal.initial s := J.deal.p.nonneg (fun _ => J.deal.r.prob_pos _)
  rw [mul_one_div] at v
  rw [mul_right_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast t)
    (mul_nonneg (Nat.cast_nonneg _) z)) ((le_div_iff₀ pz).mp v)

end Played
end
end Barrier.Lift

