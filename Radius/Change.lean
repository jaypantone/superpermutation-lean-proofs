import Round4.ModularMinor
import Round4.DisjointScreen

namespace Round4.GuardSampling
open Finset Round4.Catalogue Round4.ModularMinor Matrix
variable {S : Type} [Fintype S] {M n m : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

set_option maxHeartbeats 900000 in
/-- A change of variables on the selected columns may depend on all
the unselected guards. Its only cost is the requirement of injectivity
conditional on those guards. -/
theorem changed_minor_loss (stage : M=m+Fintype.card S) (mp : 0<m)
    (A : Matrix (Fin n) S ℤ) (col : Fin n → S) (off : Fin n → ZMod M) (B : Fin n → Nat)
    (det : (Matrix.of fun i j => A i (col j)).det≠0)
    (Z : (S ↪ Sites M) → S → ZMod M)
    (fixed : ∀ w v, (∀ s, s∉Set.range col → w s=v s) →
      ∀ s, s∉Set.range col → Z w s=Z v s)
    (recover : ∀ w v, (∀ s, s∉Set.range col → w s=v s) →
      (∀ j, Z w (col j)=Z v (col j)) → w=v) :
    let hits := univ.filter fun w : S ↪ Sites M =>
      ∀ i, (∑ j, (A i j:ZMod M)*Z w j)+off i ∈ signedBox M (B i)
    m^n*hits.card ≤ (∏ i, (2*(B i+rowNorm (Matrix.of fun v j => A v (col j)) i+1)+1))*
      Fintype.card (S ↪ Sites M) := by
  classical
  intro hits
  let C : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => A i (col j)
  have injective : Function.Injective col := by
    intro i j eq; by_contra ij; exact det (Matrix.det_zero_of_column_eq ij (fun k => congrArg (A k) eq))
  let T := Set.range col
  let O := (Tᶜ : Set S)
  let names : O ⊕ Fin n ≃ S := ((Equiv.sumComm ..).trans
    (Equiv.sumCongr (Equiv.ofInjective col injective) (Equiv.refl O))).trans (Equiv.Set.sumCompl T)
  let outside (w : S ↪ Sites M) : O ↪ Sites M := (Function.Embedding.subtype _).trans w
  let ext (y : O ↪ Sites M) (j : S) : ZMod M :=
    if h : ∃ w, outside w=y then Z h.choose j else 0
  have known (w) (j : O) : ext (outside w) j.val=Z w j.val := by
    have h : ∃ v, outside v=outside w := ⟨w,rfl⟩
    rw [show ext (outside w) j.val = Z h.choose j.val by simp only [ext,dif_pos h]]
    apply fixed _ _ _ _ j.property
    exact fun s hs => congrArg (fun f : O ↪ Sites M => f ⟨s,hs⟩) h.choose_spec
  let offset (y : O ↪ Sites M) (i) : ZMod M := (∑ j : O, (A i j.val:ZMod M)*ext y j.val)+off i
  let E (y : O ↪ Sites M) := univ.filter fun v : Fin n → ZMod M =>
    ∀ i, (∑ j, (C i j:ZMod M)*v j)+((offset y i).val:ℤ) ∈ signedBox M (B i)
  have part (w : hits) : (fun j => Z w.val (col j))∈E (outside w.val) := by
    apply mem_filter.mpr; refine ⟨mem_univ _,fun i => ?_⟩
    have test := (mem_filter.mp w.property).2 i
    have split := Equiv.sum_comp names (fun j => (A i j:ZMod M)*Z w.val j)
    rw [Fintype.sum_sum_type] at split
    change (∑ j : O, (A i j.val:ZMod M)*Z w.val j.val)+(∑ j, (C i j:ZMod M)*Z w.val (col j))=_ at split
    rw [← split] at test
    change (∑ j,(C i j:ZMod M)*Z w.val (col j)) + (((offset (outside w.val) i).val:ℤ):ZMod M) ∈ _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]; unfold offset
    rw [← add_assoc,add_comm (∑ j : Fin n, _)]
    simp_rw [known]
    exact test
  let enc (w : hits) : Σ y : O ↪ Sites M, E y :=
    ⟨outside w.val,⟨fun j => Z w.val (col j),part w⟩⟩
  have one : Function.Injective enc := by
    intro w v eq
    have left := congrArg Sigma.fst eq
    have right := congrArg (fun p : Σ y : O ↪ Sites M, E y => p.2.val) eq
    apply Subtype.ext
    exact recover w.val v.val (fun s hs => congrArg (fun f : O ↪ Sites M => f ⟨s,hs⟩) left) (congrFun right)
  let cap := ∏ i, (2*(B i+rowNorm C i+1)+1)
  have num : hits.card≤Fintype.card (O ↪ Sites M)*cap := by
    have ct := Fintype.card_le_of_injective enc one
    simp only [Fintype.card_coe,Fintype.card_sigma] at ct
    apply ct.trans
    calc
      _ ≤ ∑ _y : O ↪ Sites M, cap := sum_le_sum (fun y _ => modular_box (M := M) C det (fun i => (offset y i).val) B)
      _ = _ := by simp
  have totals : Fintype.card S = Fintype.card O+n := by simpa using (Fintype.card_congr names).symm
  let split := (Equiv.embeddingCongr names.symm (Equiv.refl (Sites M))).trans (splitGuards (Sites M) O (Fin n))
  have denom : m^n*Fintype.card (O ↪ Sites M) ≤ Fintype.card (S ↪ Sites M) := by
    rw [Fintype.card_congr split,Fintype.card_sigma]
    have each (y : O ↪ Sites M) : m^n ≤ Fintype.card (Fin n ↪ available (Sites M) y) := by
      rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
      have ac := available_card (Sites M) y
      have sites : (Sites M).card=M-1 := by simp [Sites]
      rw [sites] at ac
      have adjust : (available (Sites M) y).card+1-n=m := by omega
      simpa only [adjust] using Nat.pow_sub_le_descFactorial (available (Sites M) y).card n
    rw [Nat.mul_comm (m^n)]
    simpa using sum_le_sum (s := univ) (fun y _ => each y)
  calc
    _ ≤ m^n*(Fintype.card (O ↪ Sites M)*cap) := Nat.mul_le_mul_left _ num
    _ = cap*(m^n*Fintype.card (O ↪ Sites M)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ denom

end Round4.GuardSampling

