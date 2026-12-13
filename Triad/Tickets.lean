import Triad.ByTrack
import Triad.Hits
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-! Uniform sampling of one signed residue and exactly eight bits. -/
namespace Barrier.Gap
noncomputable section
open Finset
open scoped Classical

abbrev Bits := Fin 2 × Fin 2 × (Hue → Fin 2) × (Hue → Fin 2)

theorem bit_count : Fintype.card Bits=256 := by
  simp [Bits,Hue]

def ticket (r : ℤ) (b : Bits) : Value :=
  ⟨r,b.1,b.2.1,fun j => b.2.2.1 j,fun j => b.2.2.2 j⟩

variable {α : Type} {g : ℕ}
def Rule.bits (Q : Rule α (Fin g)) (W : Projection α (Fin g)) (x : α) : Bits :=
  ⟨⟨(Q.value W x).parity,Nat.mod_lt _ (by decide : 0<2)⟩,
   ⟨(Q.value W x).active,Nat.mod_lt _ (by decide : 0<2)⟩,
   fun c => ⟨(Q.value W x).numbers c,Nat.mod_lt _ (by decide : 0<2)⟩,
   fun c => ⟨(Q.value W x).weights c,Nat.mod_lt _ (by decide : 0<2)⟩⟩

theorem Rule.ticket (Q : Rule α (Fin g)) (W : Projection α (Fin g)) (x : α) :
    Gap.ticket (Q.lab.check Q.digit W) (Q.bits W x)=Q.value W x := rfl

def Rule.residues (Q : Rule α (Fin g)) := Ico (0:ℤ) Q.lab.modulus

namespace Rule
variable {Q : Rule α (Fin g)} {W : Projection α (Fin g)} (s : 1≤Q.lab.size)
include s

theorem pos : 0<Q.lab.modulus := by unfold Labels.modulus;omega
theorem room : Q.residues.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,pos s⟩⟩
theorem card : (Q.residues.card:ℤ)=Q.lab.modulus := by
  rw [residues,Int.card_Ico,sub_zero,Int.toNat_of_nonneg (pos s).le]
theorem valid (W : Projection α (Fin g)) : Q.lab.check Q.digit W∈Q.residues :=
  mem_Ico.mpr ⟨Int.emod_nonneg _ (pos s).ne',Int.emod_lt_of_pos _ (pos s)⟩
theorem prizes_in : prizes W Q.lab Q.digit⊆Q.residues := by
  intro r m
  obtain ⟨_,_,rfl⟩ := mem_image.mp m
  exact valid s _

theorem sixth_prob (u : ∀ i j x, x∈W i → x∈W j → i=j)
    (many : Q.lab.size≤2*((isolated W).card:ℤ)) :
    1≤6*(Lottery.uniform Q.residues (room s)).prob (fun r => r∈prizes W Q.lab Q.digit) := by
  have e := sixth Q.lab Q.digit u s many
  rw [← card s] at e
  have h : ∀ R : ℤ → Prop, (∀ r, R r ↔ r∈prizes W Q.lab Q.digit) →
      (Lottery.uniform Q.residues (room s)).prob R=
        ((prizes W Q.lab Q.digit).card:ℝ)/Q.residues.card := by
    intro R z
    have b : Q.residues.filter R=prizes W Q.lab Q.digit := by
      ext r
      simp only [mem_filter,z,and_iff_right_iff_imp]
      exact fun t => prizes_in s t
    rw [Lottery.uniform_prob,b]
  rw [h _ (fun _ => Iff.rfl),←mul_div_assoc]
  have t : (0:ℝ)<Q.residues.card := by exact_mod_cast card_pos.mpr (room s)
  rw [le_div_iff₀ t,one_mul]
  exact_mod_cast e

end Rule
end
end Barrier.Gap

