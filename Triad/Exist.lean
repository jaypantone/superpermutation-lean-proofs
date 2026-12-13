import Triad.Local
import Mathlib.Order.Interval.Finset.Nat

namespace Triad
variable {t : ℕ} {w v : Tape t} {c : Color} {i : Fin t}

theorem longest_iff : (∃ h, Longest w c h) ↔ ∃ h, Hit w c h := by
  classical
  refine ⟨fun ⟨h,e⟩ => ⟨h,e.1⟩,fun e => ?_⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ h => Nat.find_min' e h⟩

theorem extrema (h t : ℕ) (ht : h ≤ t) (f : ℕ → ℤ) :
    (∃ j, (h ≤ j ∧ j ≤ t) ∧ (∀ x, h ≤ x → x ≤ t → f j ≤ f x) ∧
       (∀ x, j < x → x ≤ t → f j < f x)) ∧
    (∃ j, (h ≤ j ∧ j ≤ t) ∧ (∀ x, h ≤ x → x ≤ t → f j ≤ f x) ∧
       (∀ x, h ≤ x → x < j → f j < f x)) := by
  let S := Finset.Icc h t
  have st : S.Nonempty := ⟨h,Finset.mem_Icc.mpr ⟨le_rfl,ht⟩⟩
  obtain ⟨a,ha,fa⟩ := Finset.exists_min_image S f st
  let A := S.filter fun j => f j = f a
  have ns : A.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have ok : ∀ j ∈ A, (h ≤ j ∧ j ≤ t) ∧ ∀ x, h ≤ x → x ≤ t → f j ≤ f x := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨jS,eq⟩
    refine ⟨Finset.mem_Icc.mp jS,fun x hx xt => ?_⟩
    rw [eq]
    exact fa x (Finset.mem_Icc.mpr ⟨hx,xt⟩)
  constructor
  · let j := A.max' ns
    have jm : j ∈ A := Finset.max'_mem _ _
    obtain ⟨a1,a2⟩ := ok j jm
    refine ⟨j,a1,a2,fun x jx xt => ?_⟩
    refine lt_of_le_of_ne (a2 x (by omega) xt) fun ex => ?_
    have xm : x ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,xt⟩,ex.symm.trans (Finset.mem_filter.mp jm).2⟩
    exact jx.not_ge (Finset.le_max' _ _ xm)
  · let j := A.min' ns
    have jm : j ∈ A := Finset.min'_mem _ _
    obtain ⟨a1,a2⟩ := ok j jm
    refine ⟨j,a1,a2,fun x hx xj => ?_⟩
    refine lt_of_le_of_ne (a2 x hx (by omega)) fun ex => ?_
    have xm : x ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hx,by omega⟩,ex.symm.trans (Finset.mem_filter.mp jm).2⟩
    exact xj.not_ge (Finset.min'_le _ _ xm)

theorem left_exists : (∃ i, Left w c i) ↔ ∃ h, Hit w c h := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨h,hh,_⟩ := e.chose
    exact ⟨h,hh.1⟩
  intro e
  obtain ⟨h,hh⟩ := longest_iff.mpr e
  obtain ⟨j,⟨hj,jt⟩,small,last⟩ := (extrema h t hh.1.lt.le (level w c)).1
  have neg := small h le_rfl hh.1.lt.le
  rw [hh.1.height] at neg
  have lt : j < t := by
    by_contra! eq
    rw [show j = t by omega,level_end] at neg
    omega
  let i : Fin t := ⟨j,lt⟩
  refine ⟨i,?_,h,hh,hj,small,last⟩
  have rise := last (i.val+1) (Nat.lt_succ_self j) lt
  rw [level_succ] at rise
  change level w c i < _ at rise
  by_contra bad
  rw [bit,ite_eq_right bad,bit] at rise
  split at rise <;> omega

theorem right_exists : (∃ i, Right v c i) ↔ ∃ h, Hit v c h := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨h,hh,_⟩ := e.chose
    exact ⟨h,hh.1⟩
  intro e
  obtain ⟨h,hh⟩ := longest_iff.mpr e
  obtain ⟨j,⟨hj,jt⟩,small,first⟩ := (extrema h t hh.1.lt.le (level v (down c))).2
  have high : level v (down c) h = 1 := by
    have f := hh.1 c (down c)
    have d : bit c (down c) = 0 := by
      have e' : ∀ z : Color, bit z (down z) = 0 := by decide
      exact e' c
    rw [d,bit_self] at f
    unfold level
    rw [up_down]
    omega
  have neg := small t hh.1.lt.le le_rfl
  rw [level_end] at neg
  have lt : h < j := by
    by_contra! eq
    rw [show j = h by omega,high] at neg
    omega
  let i : Fin t := ⟨j-1,by omega⟩
  have ei : i.val+1=j := Nat.sub_add_cancel (by omega)
  refine ⟨i,?_,h,hh,by omega,?_,?_⟩
  · have fall := first i (by omega) (by omega)
    rw [← ei,level_succ,up_down] at fall
    by_contra bad
    simp only [bit,ite_eq_right bad] at fall
    split at fall <;> omega
  · rw [ei];exact small
  · rw [ei];intro x hx xi;exact first x hx (by omega)

end Triad
