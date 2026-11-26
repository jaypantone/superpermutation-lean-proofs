import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace Round4.AffineBlocks
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r : Nat}

abbrev Point (r : Nat) (K : Type) := Fin r × K
abbrev Line (K : Type) := K × K

def point (x : Fin r ↪ K) (b : Line K) : Fin r ↪ Point r K where
  toFun i := (i,b.1*x i+b.2)
  inj' := fun _ _ e => congrArg Prod.fst e

def block (x : Fin r ↪ K) (b : Line K) : Finset (Point r K) := univ.map (point x b)

omit [Fintype K] [DecidableEq K] in
theorem mem_block (x : Fin r ↪ K) (b : Line K) (p : Point r K) :
    p∈block x b ↔ p.2=b.1*x p.1+b.2 := by
  constructor
  · intro mem; obtain ⟨i,_,rfl⟩ := mem_map.mp mem; rfl
  · intro e; exact mem_map.mpr ⟨p.1,mem_univ _,Prod.ext rfl e.symm⟩

omit [Fintype K] [DecidableEq K] in
theorem block_card (x : Fin r ↪ K) (b : Line K) : (block x b).card=r := by simp [block]

omit [Fintype K] in
theorem overlap (x : Fin r ↪ K) (b c : Line K) (ne : b≠c) :
    ((block x b)∩(block x c)).card≤1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨pb,pc⟩ := mem_inter.mp hp
  obtain ⟨qb,qc⟩ := mem_inter.mp hq
  rw [mem_block] at pb pc qb qc
  have zero : (b.1-c.1)*(x p.1-x q.1)=0 := by linear_combination -pb+pc+qb-qc
  rcases mul_eq_zero.mp zero with slope | coord
  · have slope := sub_eq_zero.mp slope
    rw [slope] at pb
    exact False.elim (ne (Prod.ext slope (by linear_combination pc-pb)))
  · have index := x.injective (sub_eq_zero.mp coord)
    exact Prod.ext index (by rw [pb,qb,index])

/-- A neighbour of the fixed line is specified by a common row and the
other line's slope. This counts actual labelled blocks. -/
theorem meeting_card (x : Fin r ↪ K) (b : Line K) :
    (univ.filter (fun c : Line K => ((block x b)∩(block x c)).Nonempty)).card ≤ r*Fintype.card K := by
  classical
  let lineAt (v : Fin r × K) : Line K := (v.2,b.1*x v.1+b.2-v.2*x v.1)
  have cover : univ.filter (fun c : Line K => ((block x b)∩(block x c)).Nonempty) ⊆ univ.image lineAt := by
    intro c hc
    obtain ⟨p,hp⟩ := (mem_filter.mp hc).2
    obtain ⟨pb,pc⟩ := mem_inter.mp hp
    rw [mem_block] at pb pc
    exact mem_image.mpr ⟨(p.1,c.1),mem_univ _,Prod.ext rfl (by dsimp [lineAt]; linear_combination pc-pb)⟩
  exact (card_le_card cover).trans (card_image_le.trans (by simp))

theorem field_abscissas (s : Nat) (pos : s≠0) (width : r≤2^s) :
    Nat.card (GaloisField 2 s) = 2^s ∧ Nonempty (Fin r ↪ GaloisField 2 s) := by
  classical
  let : Fintype (GaloisField 2 s) := Fintype.ofFinite _
  have card := GaloisField.card 2 s pos
  refine ⟨card,?_⟩
  let e := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans card :
    Fintype.card (GaloisField 2 s)=2^s)
  exact ⟨(Fin.castLEEmb width).trans e.symm.toEmbedding⟩

end Round4.AffineBlocks
