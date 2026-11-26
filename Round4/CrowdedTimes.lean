import Round4.BlockCollisions
import Round4.GuardMinor
import Round4.FrozenPhases

namespace Round4.GuardSampling
open Finset Round4.Catalogue Round4.RendererRanks
variable {S : Type} [Fintype S] {M m n d r h : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- A fixed vector of n guard locations in the original injection space.
Every other named guard is free, and each specified guard costs m⁻¹. -/
theorem placement_atom (col : Fin n ↪ S) (v : Fin n → ZMod M) (stage : M=m+Fintype.card S) (mp : 0<m) :
    let good := univ.filter (fun w : S ↪ Sites M => ∀ i, (w (col i)).val=v i)
    m^n*good.card≤Fintype.card (S ↪ Sites M) := by
  classical
  intro good
  let inside := Set.range col
  let O := (insideᶜ : Set S)
  let f (w : good) := (Function.Embedding.subtype (·∈O)).trans w.val
  have one : Function.Injective f := by
    intro w z eq
    apply Subtype.ext; apply DFunLike.ext; intro i
    by_cases within : i∈inside
    · obtain ⟨j,rfl⟩ := within
      exact Subtype.ext (((mem_filter.mp w.property).2 j).trans ((mem_filter.mp z.property).2 j).symm)
    · exact congrArg (fun b : O ↪ Sites M => b ⟨i,within⟩) eq
  have num : good.card≤Fintype.card (O ↪ Sites M) := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f one
  have tot : Fintype.card S=Fintype.card O+n := by
    have inCard : Fintype.card inside=n := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofInjective col col.injective)).symm
    have split := Fintype.card_congr (Equiv.Set.sumCompl inside)
    rw [Fintype.card_sum,inCard] at split; dsimp [O]; omega
  apply (Nat.mul_le_mul_left (m^n) num).trans
  simp only [Fintype.card_embedding_eq,Fintype.card_coe,Sites,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  rw [← Nat.descFactorial_mul_descFactorial (k := Fintype.card O) (m := Fintype.card S) (by omega)]
  apply Nat.mul_le_mul_right; rw [show Fintype.card S-Fintype.card O=n by omega]
  have adjust : (M-1-Fintype.card O)+1-n=m := by omega
  simpa only [adjust] using Nat.pow_sub_le_descFactorial (M-1-Fintype.card O) n

/-- Two distinct private guards at bare current slots are the entire
crowded-time loss. Both locations are actual sites of the same injection. -/
theorem crowded_loss (names : Fin (d+2) ↪ S) (q : Shape (d+1) M) (raw : RawGeometry r h q) (t : ZMod M)
    (st : M=m+Fintype.card S) (mp : 0<m) :
    let Ω := S ↪ Sites M
    let sites (w : Ω) := univ.image (fun l => AffineBlocks.site w (names l))
    let crowded := (univ : Finset Ω).filter (fun w =>
      1<(univ.filter (fun l => ∃ x∈sites w, (((q l).val:ZMod M)+t).val=x.val)).card)
    m^2*crowded.card≤(d+2)^4*Fintype.card Ω := by
  classical
  intro Ω sites crowded
  let I := Fin (d+2)
  let C := (univ : Finset ((I×I)×(I×I))).filter (fun p => p.2.1≠p.2.2)
  let E (p : (I×I)×(I×I)) := (univ : Finset Ω).filter (fun w =>
    (w (names p.2.1)).val=((q p.1.1).val:ZMod M)+t ∧ (w (names p.2.2)).val=((q p.1.2).val:ZMod M)+t)
  have cover : crowded⊆C.biUnion E := by
    intro w hw
    have large : 1<(univ.filter (fun l => ∃ z∈sites w, (((q l).val:ZMod M)+t).val=z.val)).card := (mem_filter.mp hw).2
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp large
    have whereAt (l : I) (hl : l∈univ.filter (fun l => ∃ x∈sites w, (((q l).val:ZMod M)+t).val=x.val)) :
        ∃ u, (w (names u)).val=((q l).val:ZMod M)+t := by
      obtain ⟨x,hx,e⟩ := (mem_filter.mp hl).2
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact ⟨u,(ZMod.val_injective M e).symm⟩
    obtain ⟨a,ha⟩ := whereAt i hi; obtain ⟨b,hb⟩ := whereAt j hj
    have diff : a≠b := by
      rintro rfl; have eq := add_right_cancel (ha.symm.trans hb)
      apply ne; apply raw.sorted.injective; apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt (q i).isLt,ZMod.val_natCast_of_lt (q j).isLt] using congrArg ZMod.val eq
    exact mem_biUnion.mpr ⟨((i,j),a,b),mem_filter.mpr ⟨mem_univ _,diff⟩,mem_filter.mpr ⟨mem_univ _,ha,hb⟩⟩
  have bound (p) (hp : p∈C) : m^2*(E p).card≤Fintype.card Ω := by
    let z := ![p.2.1,p.2.2]
    have nz : p.2.1≠p.2.2 := (mem_filter.mp hp).2
    have inject : Function.Injective z := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [z,nz,Ne.symm nz]
    let col := (⟨z,inject⟩ : Fin 2 ↪ I).trans names
    let vec : Fin 2 → ZMod M := ![((q p.1.1).val:ZMod M)+t,((q p.1.2).val:ZMod M)+t]
    apply le_trans _ (placement_atom col vec st mp)
    apply Nat.mul_le_mul_left; apply card_le_card; intro w hw
    obtain ⟨_,first,last⟩ := mem_filter.mp hw
    apply mem_filter.mpr; refine ⟨mem_univ _,fun i => ?_⟩; fin_cases i
    · exact first
    · exact last
  have total := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ m^2*∑ p∈C, (E p).card := Nat.mul_le_mul_left _ total
    _ ≤ ∑ _p∈C, Fintype.card Ω := by rw [mul_sum]; exact sum_le_sum bound
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]; apply Nat.mul_le_mul_right
      apply (card_filter_le ..).trans; simp [I]; ring_nf; rfl

end Round4.GuardSampling

