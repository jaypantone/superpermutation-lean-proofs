import Round4.GuardPatterns

namespace Round4.GuardPatterns
open Finset Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

private theorem choose_rows {n : Nat} (s : Set (Fin n → ℤ)) (bad : Finset (Fin n))
    (A : Matrix (Fin n) (Fin n) ℤ) (det : A.det≠0)
    (plain : ∀ i∉bad, A i∈s) (diff : ∀ i∈bad, ∃ a∈s, ∃ b∈s, A i=a-b) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.det≠0 ∧ ∀ i, B i∈s := by
  induction bad using Finset.induction_on generalizing A with
  | empty => exact ⟨A,det,fun i => plain i (notMem_empty i)⟩
  | @insert j bad hj ih =>
    obtain ⟨a,ha,b,hb,row⟩ := diff j (mem_insert_self ..)
    have expand : (A.updateRow j (a-b)).det=(A.updateRow j a).det-(A.updateRow j b).det :=
      (Matrix.detRowAlternating : ((Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ)).toMultilinearMap.map_update_sub A j a b
    rw [← row,updateRow_eq_self] at expand
    have replace : ∃ v∈s, (A.updateRow j v).det≠0 := by
      by_cases choice : (A.updateRow j a).det=0
      · exact ⟨b,hb,fun h => det (by simpa [choice,h] using expand)⟩
      · exact ⟨a,ha,choice⟩
    obtain ⟨v,hv,ok⟩ := replace
    apply ih (A.updateRow j v) ok
    · intro i hi; by_cases eq : i=j
      · subst i; simpa using hv
      · rw [updateRow_ne eq]; exact plain _ (by simp [eq,hi])
    · intro i hi
      have neq : i≠j := by rintro rfl; exact hj hi
      rw [updateRow_ne neq]
      exact diff i (mem_insert_of_mem hi)

set_option maxHeartbeats 1600000 in
/-- Fourteen distinct mobile/mark choices already contain five original
rows with an invertible rational minor. The determinant here is over the
integers and the five columns are actual private guard names. -/
theorem five_rows {k : Nat} (hk : 2≤k) (room : 16<Fintype.card J) (s : Finset (Choice J))
    (large : 13<s.card) :
    ∃ (rows : Fin 5 → Choice J) (col : Fin 5 → J), (∀ i, rows i∈s) ∧
      (Matrix.of fun i j => entry k (rows i) (col j)).det≠0 := by
  classical
  obtain ⟨a0,_⟩ := card_pos.mp (by omega : 0<s.card)
  obtain ⟨a,ha,b,hb,_,p,pivotP⟩ := split_three hk s large (fun _ => a0.mobile)
  obtain ⟨c,hc,d,hd,cd,q,pivotQ⟩ := split_three hk s large (fun _ => p)
  obtain ⟨e,he,f,hf,ef,t,pivotT⟩ := split_three hk s large ![p,q,q]
  obtain ⟨g,hg,h,hh,gh,u,pivotU⟩ := split_three hk s large ![p,q,t]
  let names : Fin 8 → Choice J := ![a,b,c,d,e,f,g,h]
  obtain ⟨z,generic⟩ := generic_column (k := k) names room
  let col : Fin 5 → J := ![z,p,q,t,u]
  let radi (row : Choice J) : Fin 5 → ℤ := fun j => entry k row (col j)
  let A : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![radi a,radi a-radi b,radi c-radi d,radi e-radi f,radi g-radi h]
  have az := generic 0; have bz := generic 1; have cz := generic 2; have dz := generic 3
  have ez := generic 4; have fz := generic 5; have gz := generic 6; have hz := generic 7
  dsimp [names] at az bz cz dz ez fz gz hz
  have ep := ef 0; have eq := ef 1; have gp := gh 0; have gq := gh 1; have gt := gh 2
  dsimp at ep eq gp gq gt
  have cp := cd 0
  have tri : A.IsUpperTriangular := by
    intro i j lt
    fin_cases i <;> fin_cases j <;> first
      | exfalso; revert lt; decide
      | apply sub_eq_zero.mpr; first
        | exact az.trans bz.symm | exact cz.trans dz.symm | exact ez.trans fz.symm | exact gz.trans hz.symm
        | exact cp | exact ep | exact eq | exact gp | exact gq | exact gt
  have determinant : A.det ≠ 0 := by
    apply tri.det_ne_zero_iff.mpr
    intro i; fin_cases i
    · change entry k a z≠0; rw [az]; decide
    · exact sub_ne_zero.mpr pivotP
    · exact sub_ne_zero.mpr pivotQ
    · exact sub_ne_zero.mpr pivotT
    · exact sub_ne_zero.mpr pivotU
  let P : Set (Fin 5 → ℤ) := radi '' (s : Set (Choice J))
  let bad := (univ : Finset (Fin 5)).erase 0
  have clean (i : Fin 5) (free : i∉bad) : A i∈P := by
    have i0 : i=0 := by simpa [bad] using free
    subst i; exact ⟨a,ha,rfl⟩
  have differences (i : Fin 5) (mem : i∈bad) : ∃ x∈P, ∃ y∈P, A i=x-y := by
    fin_cases i
    · simp [bad] at mem
    · exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    · exact ⟨_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,rfl⟩
    · exact ⟨_,⟨e,he,rfl⟩,_,⟨f,hf,rfl⟩,rfl⟩
    · exact ⟨_,⟨g,hg,rfl⟩,_,⟨h,hh,rfl⟩,rfl⟩
  obtain ⟨B,ok,Brow⟩ := choose_rows P bad A determinant clean differences
  choose ix ins vals using Brow
  refine ⟨ix,col,ins,?_⟩
  have same : (Matrix.of fun i j => entry k (ix i) (col j))=B := Matrix.ext (fun i j => congrFun (vals i) j)
  rwa [same]

end Round4.GuardPatterns
