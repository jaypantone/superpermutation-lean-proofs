import Round4.NativeWindows

namespace Round4.GuardPatterns
open Finset Round4.Catalogue Round4.RendererRanks
variable {M d : Nat} [NeZero M] {J : Type} [Fintype J] [DecidableEq J]

private theorem row_mass (c : Choice J) (k : Nat) (hk : 1≤k) :
    ∑ i, |entry k c i|≤(Fintype.card J:ℤ)+k := by
  have one (i) : |entry k c i|≤1+(if c.mark=some i then (k:ℤ) else 0) := by
    have distinct := c.apart
    unfold entry; split_ifs <;> simp_all; rw [abs_le]; omega
  apply (sum_le_sum (s := univ) (fun i _ => one i)).trans
  rw [sum_add_distrib]; cases eq : c.mark <;> simp

omit [NeZero M] in
/-- Replacing the reference at a tester by its bare site costs only
linearly in r. At each other guard dropping the tester changes a single
prefix count by at most one. The residual offset uses only the other
guard positions. -/
theorem drop_tester (q : Shape (d+1) M) (t : ZMod M) (j : Fin (d+2))
    (y : J → Fin M) (c : Choice J) (u : J) (unit : entry (d+2) c u=1)
    (few : Fintype.card J≤d+2) :
    let a := timeCoeff (d+2) c
    let others := (univ.erase u).image y
    let offset := (a:ZMod M)*(((q j).val:ZMod M)+t)+∑ i∈univ.erase u,
      (entry (d+2) c i:ZMod M)*(reference q t j others (y i):ZMod M)
    ∃ e : ℤ, |e|≤3*((d:ℤ)+2) ∧
      referenceOffset q t j y c = offset+((y u).val:ZMod M)+e := by
  intro a others offset
  let all := univ.image y
  have all_eq : all=insert (y u) others := by
    simp only [all,others,← image_insert,insert_erase (mem_univ u)]
  let full (i) := reference q t j all (y i)
  let base (i) : ℤ := if i=u then (y u).val else reference q t j others (y i)
  let err (i) := full i-base i
  let k := d+2
  have test : |err u|≤(k:ℤ) := by
    have removed : (all.filter (· < y u)).card≤k :=
      (card_filter_le ..).trans (card_image_le.trans (by simpa [k] using few))
    have added : (univ.filter (fun i => (((q i).val:ZMod M)+t).val<(y u).val ∧ i≠j)).card≤k :=
      (card_filter_le ..).trans (by simp [k])
    simp only [err,full,base,reference,ite_true,abs_le]; omega
  have other (i) (ne : i≠u) : |err i|≤1 := by
    have sub : others.filter (· < y i)⊆all.filter (· < y i) := filter_subset_filter _
      (all_eq ▸ subset_insert ..)
    have sup : all.filter (· < y i)⊆insert (y u) (others.filter (· < y i)) := by
      intro s hs; obtain ⟨inside,lt⟩ := mem_filter.mp hs
      rw [all_eq] at inside; exact (mem_insert.mp inside).elim
        (fun h => mem_insert.mpr (Or.inl h)) (fun h => mem_insert.mpr (Or.inr (mem_filter.mpr ⟨h,lt⟩)))
    have h1 := card_le_card sub; have h2 := (card_le_card sup).trans (card_insert_le ..)
    simp only [err,full,base,ite_eq_right ne,reference,abs_le]; omega
  let E := ∑ i, entry k c i*err i
  have weight (i) : |entry k c i*err i|≤|entry k c i|+(if i=u then (k:ℤ) else 0) := by
    by_cases h : i=u
    · subst i; change entry k c u=1 at unit; rw [unit,one_mul,ite_eq_left rfl,abs_one]; linarith [test]
    · rw [abs_mul,ite_eq_right h,add_zero]; simpa using mul_le_mul_of_nonneg_left (other i h) (abs_nonneg (entry k c i))
  have total : |E|≤3*((d:ℤ)+2) := by
    have cap := (abs_sum_le_sum_abs (fun i => entry k c i*err i) univ).trans (sum_le_sum (fun i _ => weight i))
    rw [sum_add_distrib] at cap; simp only [sum_ite_eq',mem_univ,ite_true] at cap
    have mass := row_mass c k (by dsimp [k]; omega)
    dsimp [k] at cap mass; dsimp [E,k]; omega
  refine ⟨E,total,?_⟩
  have separate (i) : (full i:ZMod M)=(base i:ZMod M)+(err i:ZMod M) := by simp [err]
  change (a:ZMod M)*_+∑ i, (entry k c i:ZMod M)*(full i:ZMod M)=_
  simp_rw [separate,mul_add]; rw [sum_add_distrib]
  have terms : (∑ i, (entry k c i:ZMod M)*(base i:ZMod M))=
      (∑ i∈univ.erase u, ((entry k c i:ZMod M)*(reference q t j others (y i):ZMod M)))+((y u).val:ZMod M) := by
    rw [← sum_erase_add (s := univ) (fun i => (entry k c i:ZMod M)*(base i:ZMod M)) (mem_univ u)]
    have eq (i) (hi : i∈univ.erase u) : base i=reference q t j others (y i) := ite_eq_right (ne_of_mem_erase hi)
    rw [sum_congr rfl (fun i hi => congrArg (fun z : ℤ => (entry k c i:ZMod M)*(z:ZMod M)) (eq i hi))]
    simp [base,k,unit]
  rw [terms]; dsimp [offset,E,k]; push_cast; ring

end Round4.GuardPatterns

