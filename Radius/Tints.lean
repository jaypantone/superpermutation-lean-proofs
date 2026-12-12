import Radius.Forecast

variable [Wave.Plan]

/-! For fixed positions, the calendar also works in reverse. A given time
residue allows only a bounded number of foreign tints. -/
namespace Radius
open Finset Round4 Round4.Catalogue Round4.RendererRanks Round4.PeriodicRepair
variable {M d r h : ℕ} [NeZero M] [NeZero r]
attribute [local instance 10] Classical.propDecidable

noncomputable def compatible (r h : ℕ) [NeZero r] (q : Shape (d+1) M) (start : ZMod M)
    (j u : Fin (d+2)) (y : Fin (d+2) → Fin M) (c : ZMod r) : Finset (ZMod r) :=
  univ.filter fun z => ∃ t : ℕ, t ≤ horizon r ∧ (t:ZMod r) = c ∧
    ∃ v, RawGeometry r h v ∧ tint r v = z ∧ SingleTime q (start+t) j u y v

theorem compatible_card (big : Wave.floor ≤ r) (ev : Even (d+2)) (div : r ∣ M)
    (room : horizon r + 1 ≤ M) (gp : 0<h-1) {q : Shape (d+1) M}
    (raw : RawGeometry r h q) (start : ZMod M)
    (j u : Fin (d+2)) {y : Fin (d+2) → Fin M} (inj : Function.Injective y)
    (few : (nearPairs (horizon r) (placed q start) y).card ≤ 10) (c : ZMod r) :
    (compatible r h q start j u y c).card ≤ 90112 := by
  classical
  let D := compatible r h q start j u y c
  have ex (z : D) : ∃ t : ℕ, t ≤ horizon r ∧ (t:ZMod r) = c ∧
      ∃ v, RawGeometry r h v ∧ tint r v = z.val ∧ SingleTime q (start+t) j u y v :=
    (mem_filter.mp z.property).2
  choose t ht he H using ex
  have bound := tint_residues r room raw start j u inj gp ev div (scales big).2.2 few t ht
    (fun i l => (he i).trans (he l).symm) Subtype.val Subtype.val_injective H
  simpa only [Fintype.card_coe] using bound

noncomputable def options (r h : ℕ) [NeZero r] (q : Shape (d+1) M) (start : ZMod M) (base : ZMod r)
    (f : Flag) (j u : Fin (d+2)) (y : Fin (d+2) → Fin M) : Finset (ZMod r) :=
  if (nearPairs (horizon r) (placed q start) y).card ≤ 10
  then (eligible r base f).biUnion (compatible r h q start j u y)
  else ∅

theorem options_card (big : Wave.floor ≤ r) (ev : Even (d+2)) (div : r ∣ M)
    (room : horizon r + 1 ≤ M) (gp : 0<h-1) {q : Shape (d+1) M}
    (raw : RawGeometry r h q) (start : ZMod M) (base : ZMod r)
    (f : Flag) (j u : Fin (d+2)) {y : Fin (d+2) → Fin M} (inj : Function.Injective y) :
    (options r h q start base f j u y).card ≤ (Wave.reach*90112) := by
  unfold options
  split
  next few =>
    exact (card_biUnion_le_card_mul _ _ _ fun c _ =>
      compatible_card big ev div room gp raw start j u inj few c).trans
        (Nat.mul_le_mul_right _ (eligible_card base f))
  next => simp

theorem qualifying {q v : Shape (d+1) M} {start t : ZMod M} {base : ZMod r}
    {f : Flag} {j u : Fin (d+2)} {y : Fin (d+2) → Fin M}
    (few : (nearPairs (horizon r) (placed q start) y).card ≤ 10)
    (ht : (t-start).val ≤ horizon r) (el : ((t-start).val:ZMod r)∈eligible r base f)
    (raw : RawGeometry r h v) (hit : SingleTime q t j u y v) :
    tint r v ∈ options r h q start base f j u y := by
  rw [options,if_pos few]
  refine mem_biUnion.mpr ⟨_,el,mem_filter.mpr ⟨mem_univ _,(t-start).val,ht,rfl,v,raw,rfl,?_⟩⟩
  rw [ZMod.natCast_zmod_val,add_sub_cancel]
  exact hit

end Radius
