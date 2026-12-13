import Triad.Batches

namespace Triad.Board
open Classical Finset
noncomputable section
variable {α : Type*} [Fintype α] {s M t L : ℕ} (T : Board α s M)

def missing (t : ℕ) : Finset (α → Tag s) :=
  univ.filter fun f => ¬ Ample t (T.qualified f)

theorem mem_none {X D I : Type*} [Fintype X] (tr : Trials X I D) (q : Finset I) (v : I → D) (x : X) :
    x ∈ tr.none q v ↔ ∀ i ∈ q, tr.observe i x ≠ v i := by
  rw [Trials.none,mem_filter,and_iff_right (mem_univ _)]

theorem shortage (h : T.Separate) (B : Batches t L M) :
    (T.missing t).card * ((3^s)*(3^s))^L ≤
    (s * 3^s * t) * (Fintype.card (α → Tag s) * (3^s*3^s-1)^L) := by
  let e (v : Block s × Fin t) := (T.dye h v.1).none (B.take v.2) (fun _ => perfect v.1)
  have sub : T.missing t ⊆ univ.biUnion e := by
    intro f hf
    by_contra bad
    apply (mem_filter.mp hf).2
    apply B.enough
    intro b j
    by_contra! be
    apply bad
    refine mem_biUnion.mpr ⟨(b,j),mem_univ _,(mem_none _ _ _ _).mpr ?_⟩
    exact fun i hi eq => be i hi ((T.mem_qualified _ _ _).mpr (T.fit_perfect f (b,i) eq))
  have card (v : Block s × Fin t) :
      (e v).card * (3^s*3^s)^L ≤ Fintype.card (α → Tag s) * (3^s*3^s-1)^L := by
    have E := (T.dye h v.1).bound (B.take v.2) (fun _ => perfect v.1)
    simpa only [e,B.count,Tag,Color,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using E
  calc
    _ ≤ (∑ v, (e v).card) * (3^s*3^s)^L :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ v, (e v).card * (3^s*3^s)^L := sum_mul _ _ _
    _ ≤ ∑ _ : Block s × Fin t, Fintype.card (α → Tag s) * (3^s*3^s-1)^L :=
      sum_le_sum fun v _ => card v
    _ = (Fintype.card (Block s) * t) *
        (Fintype.card (α → Tag s) * (3^s*3^s-1)^L) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (blocks_le s))

end
end Triad.Board
