import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace Round4.AffineBlocks
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r : Nat}

abbrev Point (r : Nat) (K : Type) := Fin r × K
abbrev Line (K : Type) := K × K

/-- Attach one direction at infinity to every ordinary affine graph. -/
def valueAt (b : Line K) : Option K → K
  | none => b.1
  | some t => b.1*t + b.2

def point (x : Fin r ≃ Option K) (b : Line K) : Fin r ↪ Point r K where
  toFun i := (i,valueAt b (x i))
  inj' := fun _ _ e => congrArg Prod.fst e

def block (x : Fin r ≃ Option K) (b : Line K) : Finset (Point r K) := univ.map (point x b)

omit [Fintype K] [DecidableEq K] in
theorem mem_block (x : Fin r ≃ Option K) (b : Line K) (p : Point r K) :
    p∈block x b ↔ p.2=valueAt b (x p.1) := by
  constructor
  · intro mem; obtain ⟨i,_,rfl⟩ := mem_map.mp mem; rfl
  · intro e; exact mem_map.mpr ⟨p.1,mem_univ _,Prod.ext rfl e.symm⟩

omit [Fintype K] [DecidableEq K] in
theorem block_card (x : Fin r ≃ Option K) (b : Line K) : (block x b).card=r := by simp [block]

omit [Fintype K] [DecidableEq K] in
theorem meeting (x : Fin r ≃ Option K) (b c : Line K) :
    ∃ i, point x b i ∈ block x c := by
  by_cases slope : b.1=c.1
  · refine ⟨x.symm none, (mem_block ..).mpr ?_⟩
    change valueAt b (x (x.symm none))=valueAt c (x (x.symm none))
    simpa [valueAt] using slope
  · let t := (c.2-b.2)/(b.1-c.1)
    refine ⟨x.symm (some t), (mem_block ..).mpr ?_⟩
    change valueAt b (x (x.symm (some t)))=valueAt c (x (x.symm (some t)))
    rw [x.apply_symm_apply,valueAt,valueAt]
    have ht : t*(b.1-c.1)=c.2-b.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr slope)
    linear_combination ht

omit [Fintype K] [DecidableEq K] in
private theorem meeting_unique {b c : Line K} (ne : b≠c) {i j : Option K}
    (hi : valueAt b i=valueAt c i) (hj : valueAt b j=valueAt c j) : i=j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some z =>
      change b.1=c.1 at hi
      change b.1*z+b.2=c.1*z+c.2 at hj
      rw [hi] at hj
      exact False.elim (ne (Prod.ext hi (add_left_cancel hj)))
  | some t =>
    change b.1*t+b.2=c.1*t+c.2 at hi
    have ns : b.1≠c.1 := by
      intro eq; rw [eq] at hi
      exact ne (Prod.ext eq (add_left_cancel hi))
    cases j with
    | none => exact False.elim (ns hj)
    | some v =>
      change b.1*v+b.2=c.1*v+c.2 at hj
      have prod : (b.1-c.1)*(t-v)=0 := by linear_combination hi-hj
      exact congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ns)))

omit [Fintype K] in
theorem overlap (x : Fin r ≃ Option K) (b c : Line K) (ne : b≠c) :
    ((block x b)∩(block x c)).card≤1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨pb,pc⟩ := mem_inter.mp hp
  obtain ⟨qb,qc⟩ := mem_inter.mp hq
  rw [mem_block] at pb pc qb qc
  have index := x.injective (meeting_unique ne (pb.symm.trans pc) (qb.symm.trans qc))
  exact Prod.ext index (by rw [pb,qb,index])

theorem meeting_card (x : Fin r ≃ Option K) (b : Line K) :
    (univ.filter (fun c : Line K => ((block x b)∩(block x c)).Nonempty)).card ≤ r*Fintype.card K := by
  have n := Fintype.card_congr x
  simp only [Fintype.card_option,Fintype.card_fin] at n
  apply (card_le_univ _).trans
  rw [show Fintype.card (Line K)=Fintype.card K*Fintype.card K by simp [Line]]
  exact Nat.mul_le_mul_right _ (by omega)

theorem field_abscissas (s : Nat) (pos : s≠0) (width : r=2^s+1) :
    Nat.card (GaloisField 2 s) = 2^s ∧ Nonempty (Fin r ≃ Option (GaloisField 2 s)) := by
  classical
  let : Fintype (GaloisField 2 s) := Fintype.ofFinite _
  have card := GaloisField.card 2 s pos
  have num : Fintype.card (GaloisField 2 s)=2^s := Nat.card_eq_fintype_card.symm.trans card
  exact ⟨card,⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_option,num,width])⟩⟩

end Round4.AffineBlocks
