import Round4.ExceptionalErasure

namespace Round4.Catalogue
variable {nOrd : Nat}

def step (l i : Nat) : Int := if l ≤ i then 1 else 0

private theorem stepForm (p : Prefix nOrd) :
    ∃ (l : Nat) (s : Int), 1 ≤ l ∧ l ≤ nOrd+1 ∧ (s=1 ∨ s= -1) ∧
      ∀ i, bitShift p.mask i = s*step l i.val := by
  cases p with
  | none =>
    exact ⟨nOrd+1,1,by omega,le_rfl,Or.inl rfl,fun i => by simp [bitShift,Prefix.mask,step,Nat.not_le_of_lt i.isLt]⟩
  | some ph =>
    obtain ⟨dir,t⟩ := ph
    cases dir with
    | false =>
      refine ⟨t.val+1,-1,by omega,by omega,Or.inr rfl,?_⟩
      intro i; by_cases h : i.val ≤ t.val
      · simp [bitShift,Prefix.mask,step,h,show ¬t.val+1 ≤ i.val by omega]
      · simp [bitShift,Prefix.mask,step,h,show t.val+1 ≤ i.val by omega]
    | true =>
      refine ⟨nOrd-t.val,1,by omega,by omega,Or.inl rfl,?_⟩
      intro i
      have h0 : ¬nOrd ≤ t.val := Nat.not_le_of_lt t.isLt
      by_cases h : nOrd ≤ i.val+t.val
      · simp [bitShift,Prefix.mask,step,h,h0,show nOrd-t.val ≤ i.val by omega]
      · simp [bitShift,Prefix.mask,step,h,h0,show ¬nOrd-t.val ≤ i.val by omega]

/-- Differences of two normalized prefix masks are signed intervals or
signed sums of two nonempty suffixes. One sign is shared by all ranks. -/
theorem prefix_patterns (p t : Prefix nOrd) :
    ∃ s : Int, (s=1 ∨ s= -1) ∧
    ((∃ l h : Nat, 1 ≤ l ∧ l ≤ h ∧ h ≤ nOrd+1 ∧ ∀ i,
      s*(bitShift p.mask i - bitShift t.mask i) = if l ≤ i.val ∧ i.val < h then 1 else 0) ∨
     (∃ l h : Nat, 1 ≤ l ∧ 1 ≤ h ∧ l ≤ nOrd ∧ h ≤ nOrd ∧ ∀ i,
      s*(bitShift p.mask i - bitShift t.mask i) = step l i.val + step h i.val)) := by
  obtain ⟨l,u,lpos,lmax,su,one⟩ := stepForm p
  obtain ⟨h,v,hpos,hmax,sv,two⟩ := stepForm t
  have ns (a : Int) (ha : a=1 ∨ a= -1) : -a=1 ∨ -a= -1 := by omega
  by_cases same : u=v
  · subst v
    by_cases le : l ≤ h
    · refine ⟨u,su,Or.inl ⟨l,h,lpos,le,hmax,?_⟩⟩
      intro i; rw [one,two]; rcases su with rfl|rfl <;> unfold step <;> split_ifs <;> omega
    · refine ⟨-u,ns u su,Or.inl ⟨h,l,hpos,by omega,lmax,?_⟩⟩
      intro i; rw [one,two]; rcases su with rfl|rfl <;> unfold step <;> split_ifs <;> omega
  · have opposite : v= -u := by omega
    subst v
    refine ⟨u,su,?_⟩
    by_cases le : nOrd < l
    · refine Or.inl ⟨h,nOrd+1,hpos,hmax,le_rfl,?_⟩
      intro i; have hi := i.isLt
      rw [one,two]; rcases su with rfl|rfl <;> unfold step <;> split_ifs <;> omega
    · by_cases he : nOrd < h
      · refine Or.inl ⟨l,nOrd+1,lpos,lmax,le_rfl,?_⟩
        intro i; have hi := i.isLt
        rw [one,two]; rcases su with rfl|rfl <;> unfold step <;> split_ifs <;> omega
      · refine Or.inr ⟨l,h,lpos,hpos,by omega,by omega,?_⟩
        intro i; rw [one,two]; rcases su with rfl|rfl <;> ring

end Round4.Catalogue
