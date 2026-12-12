import Radius.Brush
import Round4.CrowdedTimes
import Round4.MeetingWindows

namespace Radius
open Finset Round4 Round4.Catalogue Round4.AffineBlocks Round4.GuardSampling
variable {S K : Type} [Fintype S] [Field K] [Fintype K] [DecidableEq K]
variable {M m k d r h T n : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

theorem touch (names : Fin k ↪ S) {z : Fin k → ZMod M} (apart : Apart T z) (n : ℕ)
    (st : M=m+Fintype.card S) (mp : 0<m) :
    let Ω := S ↪ Sites M
    let bad := (univ : Finset Ω).filter fun w =>
      n ≤ (nearPairs T z (fun l => site w (names l))).card
    m^n*bad.card ≤ (k*(k*(T+2)))^n*Fintype.card Ω := by
  classical
  intro Ω bad
  let I := Fin n → Fin k × Fin k × Fin (T+2)
  let C := (univ : Finset I).filter fun a => Function.Injective (fun i => (a i).1)
  let E (a : I) := (univ : Finset Ω).filter fun w =>
    ∀ i, (w (names (a i).1)).val=z (a i).2.1 + ((a i).2.2.val:ZMod M)
  have cover : bad ⊆ C.biUnion E := by
    intro w hw
    let y := fun l => site w (names l)
    let hits := univ.filter fun l => brush T z ((y l).val:ZMod M)
    have many : n ≤ hits.card := ((mem_filter.mp hw).2).trans (pair_count apart y)
    let pick := (Fin.castLEEmb (many.trans_eq (Fintype.card_coe hits).symm)).trans
      (Fintype.equivFin hits).symm.toEmbedding
    have exists_pair (i : Fin n) : ∃ j : Fin k, ∃ v : Fin (T+2),
        (w (names (pick i).val)).val=z j+v.val := by
      obtain ⟨j,u,cap,e⟩ := (mem_filter.mp (pick i).property).2
      refine ⟨j,⟨u,by omega⟩,?_⟩
      change z j+u = (((w (names (pick i).val)).val.val):ZMod M) at e
      rw [ZMod.natCast_zmod_val] at e
      exact e.symm
    choose j v ok using exists_pair
    exact mem_biUnion.mpr ⟨fun i => ((pick i).val,j i,v i),
      mem_filter.mpr ⟨mem_univ _,Subtype.val_injective.comp pick.injective⟩,
      mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  have each (a : I) (ha : a∈C) : m^n*(E a).card ≤ Fintype.card Ω :=
    placement_atom ((⟨_,(mem_filter.mp ha).2⟩ : Fin n ↪ Fin k).trans names)
      (fun i => z (a i).2.1 + ((a i).2.2.val:ZMod M)) st mp
  have total := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ m^n*∑ a∈C, (E a).card := Nat.mul_le_mul_left _ total
    _ ≤ ∑ _a∈C, Fintype.card Ω := by rw [mul_sum]; exact sum_le_sum each
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]; apply Nat.mul_le_mul_right
      apply (card_filter_le ..).trans; simp only [I,card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,le_refl]

theorem crossing_budget (x : Fin (d+3) ≃ Option K) (a : Line K) (q : Shape (d+1) M)
    (raw : RawGeometry r h q) (dr : d+3=r) (st : M=m+Fintype.card (Guards x a))
    (mp : 0<m) (short : M≤2*m) (wide : T+1 ≤ 6*(1000000*r)+20) :
    let Ω := Guards x a ↪ Sites M
    let bad := (univ : Finset Ω).filter fun w => ∃ b : Neighbour x a, ∃ t : ZMod M,
      10 < (nearPairs T (placed q t) (fun l => site w (privateGuards b l))).card
    m^10*bad.card ≤ 2*(r*Fintype.card K)*(r*(r*(T+2)))^11*Fintype.card Ω := by
  classical
  intro Ω bad
  let E (p : Neighbour x a × ZMod M) := (univ : Finset Ω).filter fun w =>
    11 ≤ (nearPairs T (placed q p.2) (fun l => site w (privateGuards p.1 l))).card
  have cover : bad ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨b,t,hit⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨(b,t),mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have each (p : Neighbour x a × ZMod M) : m^11*(E p).card ≤ (r*(r*(T+2)))^11*Fintype.card Ω := by
    have le : d+2≤r := by omega
    apply (touch (privateGuards p.1) (raw_apart raw p.2 wide) 11 st mp).trans
    gcongr
  have sum : m^11*bad.card ≤ Fintype.card (Neighbour x a × ZMod M)*((r*(r*(T+2)))^11*Fintype.card Ω) := by
    calc
      _ ≤ m^11*(∑ p, (E p).card) := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ ≤ ∑ _p : Neighbour x a × ZMod M, ((r*(r*(T+2)))^11*Fintype.card Ω) := by rw [mul_sum]; exact sum_le_sum (fun i _ => each i)
      _ = _ := by simp
  have idx : Fintype.card (Neighbour x a × ZMod M)≤(r*Fintype.card K)*(2*m) := by
    rw [Fintype.card_prod,ZMod.card,← dr]; exact Nat.mul_le_mul (neighbour_count x a) short
  apply Nat.le_of_mul_le_mul_left _ mp
  calc
    _ = m^11*bad.card := by ring
    _ ≤ _ := sum.trans (Nat.mul_le_mul_right _ idx)
    _ = _ := by ring

end Radius
