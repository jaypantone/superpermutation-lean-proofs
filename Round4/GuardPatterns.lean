import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
namespace Round4.GuardPatterns
open Finset Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

/-- For a fixed meeting block, the mobile is private. A missing private
mark means the shared stationary name is marked. -/
structure Choice (J : Type) where
  mobile : J
  mark : Option J
  apart : mark ≠ some mobile
  deriving DecidableEq

def entry (k : Nat) (c : Choice J) (j : J) : ℤ :=
  1-(if j=c.mobile then 1 else 0)-(if c.mark=some j then (k:ℤ) else 0)

private theorem different {k : Nat} (hk : 2≤k) {a b : Choice J} (ne : a≠b) :
    ∃ j, entry k a j≠entry k b j := by
  by_contra! equal
  have zero (c : Choice J) j : entry k c j=0 ↔ j=c.mobile := by
    unfold entry; have distinct := c.apart; split_ifs <;> simp_all; omega
  have mark (c : Choice J) j : entry k c j=1-(k:ℤ) ↔ c.mark=some j := by
    unfold entry; have distinct := c.apart; split_ifs <;> simp_all <;> omega
  have mob := (zero b a.mobile).mp ((equal _).symm.trans ((zero a _).mpr rfl))
  have sameMark (j) : a.mark=some j ↔ b.mark=some j := by rw [← mark,← mark,equal]
  apply ne
  have ma : a.mark=b.mark := by
    cases e : a.mark with
    | some j => exact ((sameMark j).mp e).symm
    | none =>
      cases f : b.mark with
      | none => rfl
      | some j => exact (e.symm.trans ((sameMark j).mpr f))
  cases a; cases b; simp_all

private def Codes := (univ : Finset (Option (Fin 3) × Option (Fin 3))).filter
  (fun p => p.1=none ∨ p.1≠p.2)
private theorem codes_count : Codes.card=13 := by decide

/-- Fourteen different choices cannot be distinguished on any prescribed
three columns. Repeated probe columns are allowed. -/
theorem split_three {k : Nat} (hk : 2≤k) (s : Finset (Choice J)) (large : 13<s.card) (col : Fin 3 → J) :
    ∃ a∈s, ∃ b∈s, (∀ i, entry k a (col i)=entry k b (col i)) ∧ ∃ j, entry k a j≠entry k b j := by
  classical
  let loc (z : Option J) : Option (Fin 3) :=
    if hz : ∃ i, z=some (col i) then some hz.choose else none
  have decode (z i) : loc z=some i → z=some (col i) := by
    dsimp [loc]; split_ifs with hz
    · intro e; rw [← Option.some.inj e]; exact hz.choose_spec
    · simp
  have test (z z' : Option J) (eq : loc z=loc z') (i) : z=some (col i) ↔ z'=some (col i) := by
    have transfer (p q) (e : loc p=loc q) (mem : p=some (col i)) : q=some (col i) := by
      have ex : ∃ j, p=some (col j) := ⟨i,mem⟩
      have atp : loc p=some ex.choose := by simp only [loc,dite_eq_left ex]
      exact (decode q _ (e.symm.trans atp)).trans ((decode p _ atp).symm.trans mem)
    exact ⟨transfer z z' eq,transfer z' z eq.symm⟩
  let code (c : Choice J) := (loc (some c.mobile),loc c.mark)
  have maps : Set.MapsTo code (↑s) (↑Codes) := by
    intro c _; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change loc (some c.mobile)=none ∨ loc (some c.mobile)≠loc c.mark
    cases val : loc (some c.mobile) with
    | none => exact Or.inl rfl
    | some j => exact Or.inr (fun e => c.apart ((decode _ _ e.symm).trans (decode _ _ val).symm))
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (codes_count ▸ large : Codes.card<s.card) maps
  refine ⟨a,ha,b,hb,?_,different hk ne⟩
  intro i
  have m := test (some a.mobile) (some b.mobile) (congrArg Prod.fst eq) i
  have x := test a.mark b.mark (congrArg Prod.snd eq) i
  simp only [Option.some.injEq] at m
  have mob : col i=a.mobile ↔ col i=b.mobile := ⟨fun h => ((m.mp h.symm)).symm,fun h => ((m.mpr h.symm)).symm⟩
  simp only [entry,propext mob,propext x]

theorem generic_column {k n : Nat} (rows : Fin n → Choice J) (room : 2*n<Fintype.card J) :
    ∃ j, ∀ i, entry k (rows i) j=1 := by
  classical
  let exceptional (c : Choice J) := insert c.mobile c.mark.toFinset
  have two (c : Choice J) : (exceptional c).card≤2 := by
    apply (card_insert_le _ _).trans
    cases e : c.mark <;> simp
  let excluded := univ.biUnion (fun i => exceptional (rows i))
  have cap : excluded.card≤2*n := (card_biUnion_le).trans (by
    calc
      _ ≤ ∑ _i : Fin n, 2 := sum_le_sum (fun i _ => two (rows i))
      _ = _ := by simp [Nat.mul_comm])
  obtain ⟨j,_,free⟩ := exists_mem_notMem_of_card_lt_card (s := excluded) (t := univ)
    (by simpa using cap.trans_lt room)
  refine ⟨j,fun i => ?_⟩
  have out : j∉exceptional (rows i) := fun e => free (mem_biUnion.mpr ⟨i,mem_univ _,e⟩)
  have a : j≠(rows i).mobile := fun e => out (mem_insert.mpr (Or.inl e))
  have b : (rows i).mark≠some j := by
    intro e; apply out; simp [exceptional,e]
  simp [entry,a,b]

end Round4.GuardPatterns
