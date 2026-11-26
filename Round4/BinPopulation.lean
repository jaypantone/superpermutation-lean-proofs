import Round4.TruncatedDraws
import Round4.SortedPopulation

namespace Round4.Catalogue
open Finset
variable {M d : Nat} [NeZero M]

omit [NeZero M] in
/-- Uniform atom bound for any independent site of a truncated draw. -/
theorem free_site_loss (J : Nat) (hJ : J ≤ M) (B : Finset (ZMod M)) (i : Fin (d+1)) :
    ((truncatedDraws M J (d+1)).filter fun w => w i ∈ B).card ≤ B.card * J^d := by
  classical
  let encode (w : Fin (d+1) → ZMod M) := (w i,fun j => w (i.succAbove j))
  have inj : Function.Injective encode := by
    intro a b e; funext j
    refine i.succAboveCases (congrArg Prod.fst e) (fun t => congrFun (congrArg Prod.snd e) t) j
  have maps (w) (hw : w ∈ (truncatedDraws M J (d+1)).filter fun w => w i ∈ B) :
      encode w ∈ B ×ˢ truncatedDraws M J d := by
    obtain ⟨hw,hit⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨hit,Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hw _⟩
  simpa [card_product,truncated_draws_card J hJ] using card_le_card_of_injOn encode maps inj.injOn

omit [NeZero M] in
/-- Sites within margin w of any mesh endpoint, including the end of the
possibly shorter final bin. -/
def binBoundary (M L w : Nat) : Finset (ZMod M) :=
  let centers := insert M ((range (M/L+1)).image (fun i => L*i))
  centers.biUnion fun a => (Icc (a-w) (a+w)).image (Nat.cast : Nat → ZMod M)

omit [NeZero M] in
theorem bin_boundary_card (L w : Nat) :
    (binBoundary M L w).card ≤ (M/L+2)*(2*w+1) := by
  let C := insert M ((range (M/L+1)).image (fun i => L*i))
  have c : C.card ≤ M/L+2 := by
    have t := card_insert_le M ((range (M/L+1)).image (fun i => L*i))
    have bound := (card_image_le (s := range (M/L+1)) (f := fun i => L*i)).trans (card_range _).le
    dsimp [C]; omega
  apply (card_biUnion_le_card_mul C _ (2*w+1) ?_).trans (Nat.mul_le_mul_right _ c)
  intro a _
  apply card_image_le.trans
  rw [Nat.card_Icc]; omega

theorem good_margin_of_avoid {L w : Nat} (pos : 0<L) (v : ZMod M) (safe : v ∉ binBoundary M L w) :
    w < v.val%L ∧ v.val%L+w<L ∧ v.val+w<M := by
  let C := insert M ((range (M/L+1)).image (fun i => L*i))
  have far (a) (ha : a∈C) : ¬(a-w ≤ v.val ∧ v.val ≤ a+w) := by
    intro hx; exact safe (mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨v.val,mem_Icc.mpr hx,ZMod.natCast_zmod_val _⟩⟩)
  have upper := far M (mem_insert_self ..)
  have modlt := Nat.mod_lt v.val pos
  have divId := Nat.mod_add_div v.val L
  have bound := v.val_lt
  have bin : v.val/L ≤ M/L := Nat.div_le_div_right (Nat.le_of_lt bound)
  have center (j) (hj : j≤M/L) : L*j ∈ C :=
    mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
  have lower := far _ (center _ bin)
  have left : w < v.val%L := by omega
  have outer : v.val+w < M := by omega
  refine ⟨left,?_,outer⟩
  by_cases fit : v.val/L+1 ≤ M/L
  · have right := far _ (center _ fit)
    rw [Nat.mul_add,Nat.mul_one] at right
    omega
  · have large : M < (v.val/L+1)*L := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (v.val/L) L] at large; omega

/-- A union bound for all ordinary sites, including the dependent one. -/
theorem bin_population_loss (J L w : Nat) (hJ : J ≤ M) (hL : 0<L) :
    ((truncatedDraws M J (d+1)).filter fun y => ∃ i,
      let v := completeSample y i
      ¬(w < v.val%L ∧ v.val%L+w<L ∧ v.val+w<M)).card ≤
        (d+2)*((M/L+2)*(2*w+1))*J^d := by
  classical
  let B := binBoundary M L w
  let E (i : Fin (d+2)) := (truncatedDraws M J (d+1)).filter fun y => completeSample y i ∈ B
  have cover : ((truncatedDraws M J (d+1)).filter fun y => ∃ i,
      let v := completeSample y i
      ¬(w < v.val%L ∧ v.val%L+w<L ∧ v.val+w<M)) ⊆ univ.biUnion E := by
    intro y hy; obtain ⟨m,i,bad⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨m,by
      by_contra safe; exact bad (good_margin_of_avoid hL _ safe)⟩⟩
  have cap (i : Fin (d+2)) (_ : i∈univ) : (E i).card ≤ B.card*J^d := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [E,completeSample] using dependent_site_loss (d := d) J hJ B
    · simpa [E,completeSample] using free_site_loss J hJ B j
  have all := (card_le_card cover).trans (card_biUnion_le_card_mul univ E _ cap)
  simp only [card_univ,Fintype.card_fin] at all
  exact all.trans (by rw [Nat.mul_assoc]; gcongr; apply bin_boundary_card)

end Round4.Catalogue
