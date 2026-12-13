import Triad.Tickets

/-! The random constants on one track. Only a single residue
and the correct eight-bit string need to be tested for a given
stationary state. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Gap

structure Played (α : Type) (g k : ℕ) (Z : Type) where
  rule : Rule α (Fin g)
  size : 1≤rule.lab.size
  constants : Lottery Z
  guides : ℤ → Bits → Z → Guide α g
  common : ∀ r b z, (guides r b z).rule=rule
  goal : ∀ r b z, (guides r b z).goal=ticket r b
  ok : ∀ r b z, (guides r b z).OK k

namespace Played
variable {α Z : Type} {g k : ℕ} (J : Played α g k Z)

def deal (J : Played α g k Z) : Deal α g k where
  A := ℤ
  B := Bits × Z
  p := Lottery.uniform J.rule.residues (Rule.room J.size)
  r := (Lottery.all Bits).both J.constants
  guide r v := J.guides r v.1 v.2
  safe _ _ := J.ok _ _ _
  fixed _ _ _ := by simp only [Guide.check,J.common,J.goal,ticket]

def residue (s : Local α g) := J.rule.lab.check J.rule.digit s.W
def bits (s : Local α g) := J.rule.bits s.W s.x
def on (s : Local α g) (z : Z) := J.guides (J.residue s) (J.bits s) z

theorem on_rule (s : Local α g) (z : Z) : (J.on s z).rule=J.rule := J.common ..
theorem on_value (s : Local α g) (z : Z) : (J.on s z).goal=J.rule.value s.W s.x := by
  rw [on,J.goal];rfl

theorem only_residue {s : Local α g} {r : ℤ} {b : Bits} {z : Z} (l : (J.guides r b z).launch s) :
    J.residue s=r := by
  obtain ⟨M,C,p,e⟩ := l
  have t := J.ok r b z
  have m := t.long M C p
  have u : C.source s := by
    rw [←e]
    exact List.mem_map.mpr ((t.trail _ _ p).first (by rintro h;rw [h] at m;contradiction))
  have v := t.good M s ⟨_,p,Or.inr u⟩
  rw [J.common,J.goal] at v
  exact congrArg Value.residue v

theorem one_flag {X : Type} {S : Finset X} {b : X} (t : b∈S) :
    (∑ x∈S, flag (x=b))=1 := by
  rw [sum_eq_single_of_mem b t (fun _ _ ne => by simp [flag,ne])]
  simp [flag]

theorem bit_prob (b : Bits) : (Lottery.all Bits).prob (fun u => u=b)=1/256 := by
  rw [Lottery.prob,Lottery.all_avg,bit_count]
  rw [one_flag (mem_univ b)]; norm_num

theorem residue_prob (s : Local α g) :
    (Lottery.uniform J.rule.residues (Rule.room J.size)).prob (fun r => r=J.residue s)=
      1/(J.rule.residues.card:ℝ) := by
  have t : J.residue s∈J.rule.residues := Rule.valid J.size _
  change (∑ r∈J.rule.residues, flag (r=J.residue s))/(J.rule.residues.card:ℝ)=_
  rw [one_flag t]

theorem boost (s : Local α g) (P : Bits → Z → Prop) :
    J.constants.prob (P (J.bits s))/256 ≤
    ((Lottery.all Bits).both J.constants).prob (fun v => P v.1 v.2) := by
  let t := J.constants.prob (P (J.bits s))
  have r : ∀ b, flag (b=J.bits s)*t ≤ J.constants.prob (P b) := by
    intro b
    by_cases e : b=J.bits s
    · simp [e,flag,t]
    simpa [e,flag] using J.constants.prob_pos (P b)
  have v := (Lottery.all Bits).mono r
  rw [Lottery.mul_right,← show (Lottery.all Bits).prob (fun b => b=J.bits s)=
    (Lottery.all Bits).avg (fun b => flag (b=J.bits s)) from rfl,bit_prob] at v
  apply le_trans _ v
  unfold t; apply le_of_eq;ring

end Played
end
end Barrier.Lift

