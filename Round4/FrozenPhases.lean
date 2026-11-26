import Round4.ReferenceRanks

namespace Round4.RendererRanks
open Finset Round4.Catalogue
variable {M d r h : Nat} [NeZero M]

def nextSite (z : ZMod M) (b : Bool) : Nat := (z+(b.toNat:ZMod M)).val

private theorem step_site (z : ZMod M) (b : Bool) (inside : z.val+1<M) :
    nextSite z b=z.val+b.toNat := by
  have fit : z.val+b.toNat<M := by cases b <;> simp <;> omega
  unfold nextSite
  rw [← ZMod.natCast_zmod_val z,← Nat.cast_add,ZMod.val_natCast_of_lt fit,ZMod.val_natCast_of_lt z.val_lt]

/-- The critical bits are on the shared slot, the wrapping slot, and the
slots exactly at the named private guards. At fixed time a binary move
elsewhere preserves all the stationary erased ranks. -/
def critical (q : Shape (d+1) M) (t : ZMod M) (j : Fin (d+2)) (P : Finset (Fin M)) :=
  insert j (univ.filter (fun l => (((q l).val:ZMod M)+t).val+1=M ∨
    ∃ x∈P, (((q l).val:ZMod M)+t).val=x.val))

def frozenRank (q : Shape (d+1) M) (t : ZMod M) (j u : Fin (d+2)) (y : Fin (d+2) → Fin M)
    (p : Fin (d+2) → Bool) (v : Fin (d+2)) : Nat :=
  let cuts l := nextSite (((q l).val:ZMod M)+t) (p l)
  let atX := if v=u then cuts j else (y v).val
  atX-((univ.image y).filter fun a => a.val<atX).card+
    (univ.filter fun l => l≠j ∧ (if v=u then cuts l<atX else cuts l≤atX)).card

private theorem bare_inj {q : Shape (d+1) M} (raw : RawGeometry r h q) (t : ZMod M) :
    Function.Injective (fun i => (((q i).val:ZMod M)+t).val) := by
  intro i j eq
  have h := add_right_cancel (ZMod.val_injective M eq)
  apply raw.sorted.injective; apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt (q i).isLt,ZMod.val_natCast_of_lt (q j).isLt] using congrArg ZMod.val h

theorem critical_size {q : Shape (d+1) M} (raw : RawGeometry r h q) (t : ZMod M) (j : Fin (d+2)) (P : Finset (Fin M))
    (sparse : (univ.filter (fun l => ∃ x∈P, (((q l).val:ZMod M)+t).val=x.val)).card≤1) :
    (critical q t j P).card≤3 := by
  let seam := univ.filter (fun l => (((q l).val:ZMod M)+t).val+1=M)
  let guards := univ.filter (fun l => ∃ x∈P, (((q l).val:ZMod M)+t).val=x.val)
  have one : seam.card≤1 := card_le_one.mpr (fun a ha b hb =>
    bare_inj raw t (Nat.add_right_cancel (((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm)))
  have eq : critical q t j P=insert j (seam∪guards) := by ext; simp [critical,seam,guards]
  rw [eq]; exact (card_insert_le ..).trans (by have := card_union_le seam guards; change guards.card≤1 at sparse; omega)

theorem frozen_agrees {q : Shape (d+1) M} (raw : RawGeometry r h q) (t : ZMod M) (j u : Fin (d+2))
    (y : Fin (d+2) → Fin M) (p p' : Fin (d+2) → Bool)
    (same : ∀ l∈critical q t j (univ.image y), p l=p' l) :
    frozenRank q t j u y p=frozenRank q t j u y p' := by
  let z (l : Fin (d+2)) := ((q l).val:ZMod M)+t
  have sameJ : p j=p' j := same j (mem_insert_self ..)
  have ordered (l) (ne : l≠j) : ∀ v, (if v=u then nextSite (z l) (p l)<nextSite (z j) (p j) else nextSite (z l) (p l)≤(y v).val) ↔
      (if v=u then nextSite (z l) (p' l)<nextSite (z j) (p j) else nextSite (z l) (p' l)≤(y v).val) := by
    intro v; by_cases criticalBit : l∈critical q t j (univ.image y)
    · rw [same l criticalBit]
    have outside : ¬((z l).val+1=M ∨ ∃ x∈univ.image y, (z l).val=x.val) :=
      fun yes => criticalBit (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,yes⟩))
    have fit : (z l).val+1<M := by have := (z l).val_lt; omega
    rw [step_site _ _ fit,step_site _ _ fit]
    have bits (b : Bool) : b.toNat≤1 := by cases b <;> decide
    by_cases shared : v=u
    · simp only [ite_eq_left shared]
      have dist : (z l).val+1≠nextSite (z j) (p j) := by
        intro eq; have cast := congrArg (fun n : Nat => (n:ZMod M)) eq
        simp only [Nat.cast_add,Nat.cast_one,nextSite,ZMod.natCast_zmod_val] at cast
        apply raw.zeroSeparated l j ne (1-((p j).toNat:ℤ)) (by have := bits (p j); rw [abs_le]; omega)
        dsimp [z] at cast; push_cast; linear_combination -cast
      have b := bits (p l); have b' := bits (p' l); omega
    · simp only [ite_eq_right shared]
      have neq : (z l).val≠(y v).val := fun h => outside (Or.inr ⟨y v,mem_image.mpr ⟨v,mem_univ _,rfl⟩,h⟩)
      have b := bits (p l); have b' := bits (p' l); omega
  funext v
  unfold frozenRank; dsimp only
  simp only [← sameJ]
  congr 1; apply congrArg Finset.card; ext l
  simp only [mem_filter,mem_univ,true_and]
  by_cases ne : l=j
  · simp [ne]
  · apply and_congr_right; intro _
    have h := ordered l ne v
    by_cases hv : v=u <;> simpa only [hv,ite_true,ite_false,z] using h

end Round4.RendererRanks

