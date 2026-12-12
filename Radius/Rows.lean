import Round4.GuardPatterns
namespace Round4.GuardPatterns
open Finset Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

private theorem distinguish {k : Nat} (hk : 2≤k) {a b : Choice J} (ne : a≠b) :
    ∃ j, entry k a j≠entry k b j := by
  by_contra! equal
  have zero (c : Choice J) j : entry k c j=0 ↔ j=c.mobile := by
    unfold entry; have distinct := c.apart; split_ifs <;> simp_all; omega
  have mark (c : Choice J) j : entry k c j=1-(k:ℤ) ↔ c.mark=some j := by
    unfold entry; have distinct := c.apart; split_ifs <;> simp_all <;> omega
  have mob := (zero b a.mobile).mp ((equal _).symm.trans ((zero a _).mpr rfl))
  have sameMark (j) : a.mark=some j ↔ b.mark=some j := by rw [← mark,← mark,equal]
  apply ne
  have ma : a.mark=b.mark := by
    cases e : a.mark with
    | some j => exact ((sameMark j).mp e).symm
    | none =>
      cases f : b.mark with
      | none => rfl
      | some j => exact (e.symm.trans ((sameMark j).mpr f))
  cases a; cases b; simp_all

theorem split_any {k n : Nat} (hk : 2≤k) (s : Finset (Choice J)) (large : (n+1)^2<s.card) (col : Fin n → J) :
    ∃ a∈s, ∃ b∈s, (∀ i, entry k a (col i)=entry k b (col i)) ∧ ∃ j, entry k a j≠entry k b j := by
  classical
  let loc (z : Option J) : Option (Fin n) :=
    if hz : ∃ i, z=some (col i) then some hz.choose else none
  have decode (z i) : loc z=some i → z=some (col i) := by
    dsimp [loc]; split_ifs with hz
    · intro e; rw [← Option.some.inj e]; exact hz.choose_spec
    · simp
  have test (z z' : Option J) (eq : loc z=loc z') (i) : z=some (col i) ↔ z'=some (col i) := by
    have transfer (p q) (e : loc p=loc q) (mem : p=some (col i)) : q=some (col i) := by
      have ex : ∃ j, p=some (col j) := ⟨i,mem⟩
      have atp : loc p=some ex.choose := by simp only [loc,dite_eq_left ex]
      exact (decode q _ (e.symm.trans atp)).trans ((decode p _ atp).symm.trans mem)
    exact ⟨transfer z z' eq,transfer z' z eq.symm⟩
  let code (c : Choice J) := (loc (some c.mobile),loc c.mark)
  have cap : (univ : Finset (Option (Fin n) × Option (Fin n))).card<s.card := by
    simpa [pow_two] using large
  obtain ⟨a,ha,b,hb,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to cap
    (show Set.MapsTo code (↑s) ↑(univ : Finset (Option (Fin n) × Option (Fin n))) from fun c _ => mem_univ _)
  refine ⟨a,ha,b,hb,?_,distinguish hk ne⟩
  intro i
  have m := test (some a.mobile) (some b.mobile) (congrArg Prod.fst eq) i
  have x := test a.mark b.mark (congrArg Prod.snd eq) i
  simp only [Option.some.injEq] at m
  have mob : col i=a.mobile ↔ col i=b.mobile := ⟨fun h => ((m.mp h.symm)).symm,fun h => ((m.mpr h.symm)).symm⟩
  simp only [entry,propext mob,propext x]

private theorem resolve_rows {n : Nat} (s : Set (Fin n → ℤ)) (bad : Finset (Fin n))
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


private theorem pivots {k : Nat} (hk : 2≤k) (s : Finset (Choice J)) (n : ℕ)
    (large : n^2<s.card) :
    ∃ (a b : Fin n → Choice J) (col : Fin n → J), (∀ i, a i∈s) ∧ (∀ i, b i∈s) ∧
      (∀ i j, j < i → entry k (a i) (col j)=entry k (b i) (col j)) ∧
      ∀ i, entry k (a i) (col i)≠entry k (b i) (col i) := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,b,col,ha,hb,tri,diag⟩ := ih ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans_lt large)
    obtain ⟨p,hp,q,hq,eq,z,ne⟩ := split_any hk s large col
    refine ⟨Fin.snoc a p,Fin.snoc b q,Fin.snoc col z,?_,?_,?_,?_⟩
    · intro i; cases i using Fin.lastCases with
      | last => simpa using hp
      | cast i => simpa using ha i
    · intro i; cases i using Fin.lastCases with
      | last => simpa using hq
      | cast i => simpa using hb i
    · intro i j lt
      cases j using Fin.lastCases with
      | last => exact False.elim ((not_lt_of_ge (Fin.le_last i)) lt)
      | cast j =>
        cases i using Fin.lastCases with
        | last => simpa using eq j
        | cast i => simpa using tri i j (by simpa using lt)
    · intro i; cases i using Fin.lastCases with
      | last => simpa using ne
      | cast i => simpa using diag i

/-- Mobile/mark pairs force a minor of every order n for which their number exceeds n². -/
theorem many_rows {k n : Nat} (hk : 2≤k) (s : Finset (Choice J))
    (large : n^2<s.card) :
    ∃ (rows : Fin n → Choice J) (col : Fin n → J), (∀ i, rows i∈s) ∧
      (Matrix.of fun i j => entry k (rows i) (col j)).det≠0 := by
  classical
  obtain ⟨a,b,col,ha,hb,tri,diag⟩ := pivots hk s n large
  let radi (r : Choice J) : Fin n → ℤ := fun j => entry k r (col j)
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i => radi (a i)-radi (b i)
  have upper : A.IsUpperTriangular := fun i j lt => sub_eq_zero.mpr (tri i j lt)
  have determinant : A.det ≠ 0 := upper.det_ne_zero_iff.mpr fun i => sub_ne_zero.mpr (diag i)
  let P : Set (Fin n → ℤ) := radi '' (s : Set (Choice J))
  have differences (i : Fin n) (_ : i∈(univ : Finset (Fin n))) : ∃ x∈P, ∃ y∈P, A i=x-y :=
    ⟨_,⟨a i,ha i,rfl⟩,_,⟨b i,hb i,rfl⟩,rfl⟩
  obtain ⟨B,ok,Brow⟩ := resolve_rows P univ A determinant (by simp) differences
  choose ix ins vals using Brow
  refine ⟨ix,col,ins,?_⟩
  have same : (Matrix.of fun i j => entry k (ix i) (col j))=B := Matrix.ext (fun i j => congrFun (vals i) j)
  rwa [same]

end Round4.GuardPatterns
