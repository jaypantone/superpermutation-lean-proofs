import Round4.TraceCircles

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision FiniteRoles
variable {C : Type} [DecidableEq C] {k : Nat}

private theorem two_roles (A B : Role k ≃ C) (j : Fin k)
    (outside : ∀ i, i≠j → A (some i)=B (some i)) : B=A ∨ B=update j A := by
  have remaining (s : Role k) (end_ : s=none ∨ s=some j) :
      B s=A none ∨ B s=A (some j) := by
    obtain ⟨r,eq⟩ := A.surjective (B s)
    cases r with
    | none => exact Or.inl eq.symm
    | some i =>
      by_cases ij : i=j
      · subst i; exact Or.inr eq.symm
      have id := B.injective ((outside i ij).symm.trans eq)
      rcases end_ with rfl|rfl <;> simp_all
  rcases remaining none (Or.inl rfl) with old|new_
  · left; ext1 s; cases s with
    | none => exact old
    | some i =>
      by_cases ij : i=j
      · subst i; rcases remaining (some j) (Or.inr rfl) with clash|yes
        · exact False.elim (Option.some_ne_none j (B.injective (clash.trans old.symm)))
        · exact yes
      · exact (outside i ij).symm
  · right; ext1 s; cases s with
    | none => simpa using new_
    | some i =>
      by_cases ij : i=j
      · subst i; rcases remaining (some j) (Or.inr rfl) with yes|clash
        · simpa using yes
        · exact False.elim (Option.some_ne_none j (B.injective (clash.trans new_.symm)))
      · exact (outside i ij).symm.trans (update_other j i A ij).symm

private theorem read_swap (g j : Fin k) (A : Role k ≃ C) :
    atGap g (update j A)=(atGap g A).map (Equiv.swap (A none) (A (some j))) := by
  let swap := Equiv.swap (A none) (A (some j))
  have labels (i : Fin k) : update j A (some i)=swap (A (some i)) := by
    by_cases ij : i=j
    · subst i; simp [swap]
    · rw [update_other j i A ij]; symm; apply Equiv.swap_apply_of_ne_of_ne <;> simp [ij]
  simp [atGap,reading,List.map_map,Function.comp_def,labels,swap]

private theorem next_gap {j g : Fin k} (next : before g=j) (A : Role k ≃ C) :
    (atGap j A).IsRotated (atGap g (update j A)) := by
  let all := List.finRange k
  let p := all.take j.val
  let q := all.drop (j.val+1)
  have lt : j.val<all.length := by simpa [all] using j.isLt
  have tk : all.take (j.val+1)=p++[j] := by simp [p,List.take_succ_eq_append_getElem lt,all]
  have dr : all.drop j.val=j::q := by rw [List.drop_eq_getElem_cons lt]; simp [all,q]
  have full : p++[j]++q=all := by rw [← tk]; exact List.take_append_drop .. 
  have move := read_sweep p [j] q A (full ▸ List.nodup_finRange _)
  have eq : atGap j A=reading (all.take (j.val+1)) (all.drop (j.val+1)) (update j A) := by
    change reading p (all.drop j.val) A=_
    rw [dr,tk]; exact move
  rw [eq]; have pos := congrArg Fin.val next; dsimp only [before] at pos
  by_cases zero : g.val=0
  · have atEnd : j.val+1=k := by simp [zero] at pos; omega
    rw [atEnd,List.take_of_length_le (by simp [all]),List.drop_of_length_le (by simp [all])]
    simpa [atGap,all,zero] using boundary_turn (List.finRange k) (update j A)
  · have inside : j.val+1=g.val := by simp [zero] at pos; omega
    rw [inside]; rfl

def EqualOrSwap (x y : C) (l u : List C) : Prop :=
  l.IsRotated u ∨ (l.map (Equiv.swap x y)).IsRotated u

private theorem twice (x y : C) (l : List C) : (l.map (Equiv.swap x y)).map (Equiv.swap x y)=l := by
  simp [List.map_map,Function.comp_def]

theorem EqualOrSwap.symm {x y : C} {l u : List C} (h : EqualOrSwap x y l u) : EqualOrSwap x y u l := by
  rcases h with same|sw
  · exact Or.inl same.symm
  · exact Or.inr (by simpa only [twice] using sw.symm.map (Equiv.swap x y))

theorem EqualOrSwap.trans {x y : C} {l u v : List C} (h : EqualOrSwap x y l u) (h' : EqualOrSwap x y u v) :
    EqualOrSwap x y l v := by
  rcases h with l1|l1 <;> rcases h' with l2|l2
  · exact Or.inl (l1.trans l2)
  · exact Or.inr ((l1.map _).trans l2)
  · exact Or.inr (l1.trans l2)
  · exact Or.inl (by simpa only [twice] using (l1.map _).trans l2)

/-- Readings which agree off a single stationary slot, with either
identical gaps or the gaps on its two sides, are the same circle or
differ by the transposition of exactly the two unobserved names. -/
theorem missing_reading (A B : Role k ≃ C) (j g g' : Fin k)
    (outside : ∀ i, i≠j → A (some i)=B (some i))
    (near : g=g' ∨ (g=j ∧ before g'=j) ∨ (before g=j ∧ g'=j)) :
    EqualOrSwap (A none) (A (some j)) (atGap g A) (atGap g' B) := by
  let x := A none; let y := A (some j)
  have changeNames t : EqualOrSwap x y (atGap t A) (atGap t (update j A)) := Or.inr (by rw [read_swap])
  have forward {t : Fin k} (n : before t=j) : EqualOrSwap x y (atGap j A) (atGap t A) :=
    (EqualOrSwap.trans (Or.inl (next_gap n A)) (changeNames t).symm)
  have move : EqualOrSwap x y (atGap g A) (atGap g' A) := by
    rcases near with rfl|⟨rfl,h⟩|⟨h,rfl⟩
    · exact Or.inl (List.IsRotated.refl _)
    · exact forward h
    · exact (forward h).symm
  rcases two_roles A B j outside with rfl|rfl
  · exact move
  · exact move.trans (changeNames g')

end Round4.PeriodicRepair

