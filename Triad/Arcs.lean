import Triad.Crossing

/-! The endpoint convention for a projected run. Anchor gaps increase
in chronological order. Within a gap the number of residents before
an insertion decreases in chronological order. -/
namespace Barrier.Circle
open Triad

structure Position where
  gap : ℕ
  left : ℕ

def BeforeEq (a b : Position) :=
  a.gap < b.gap ∨ (a.gap=b.gap ∧ b.left ≤ a.left)

/-- Arrival is between residents and departure is after the second.
Slides follow the circular order opposite to chronology. -/
def Visits (entry exit : ℕ) (z : Position) :=
  if exit < entry then BeforeEq ⟨exit,2⟩ z ∧ BeforeEq z ⟨entry,1⟩
  else BeforeEq ⟨exit,2⟩ z ∨ BeforeEq z ⟨entry,1⟩

def OutsideLeft (a l r : ℕ) := (a < l ∧ a < r) ∨ (l < a ∧ r < a)
def OutsideRight (l r b : ℕ) := (l < b ∧ r < b) ∨ (b < l ∧ b < r)

variable {a b s x y : ℕ}

theorem leaving (e : OutsideLeft a x s) (v : Visits a x ⟨s,2⟩) : x ≤ s := by
  unfold OutsideLeft at e
  simp only [Visits,BeforeEq] at v
  split at v <;> omega

theorem entering (e : OutsideRight s y b) (v : Visits y b ⟨s,0⟩) : s < y := by
  unfold OutsideRight at e
  simp only [Visits,BeforeEq] at v
  split at v <;> omega

structure Meeting (a x y b s : ℕ) : Prop where
  exit : OutsideLeft a x s
  entry : OutsideRight s y b
  left : Visits a x ⟨s,2⟩
  right : Visits y b ⟨s,0⟩

theorem Meeting.ordered (e : Meeting a x y b s) : x≤s ∧ s<y :=
  ⟨leaving e.exit e.left,entering e.entry e.right⟩

variable {r w k h t : ℕ} {i j l : Slot r w}

theorem slots (i j : Slot r w) : Earlier i j ∨ i=j ∨ Earlier j i := by
  unfold Earlier
  by_cases eq : i.1=j.1 ∧ i.2=j.2
  · exact Or.inr (Or.inl (Prod.ext eq.1 eq.2))
  omega

/-- Only the actual three site comparisons are needed. No ordering
among other blocks of a depth or among unused sections is prescribed. -/
structure Ordered (k t h : ℕ) (j i l : Slot r w) (x s y : ℕ) : Prop where
  lower : t<k → s<x
  upper : h<t → y<s
  out : k=t → Earlier i j → s<x
  back : h=t → Earlier l i → y<s
  exact : h=t → l=i → y=s

theorem Ordered.forced (ord : Ordered k t h j i l x s y)
    (e : Meeting a x y b s) : NoLater k j t i ∧ Later h l t i := by
  obtain ⟨before,after⟩ := e.ordered
  constructor
  · rcases lt_trichotomy k t with u|u|u
    · exact Or.inl u
    · rcases slots j i with p|p|p
      · exact Or.inr ⟨u,Or.inr p⟩
      · exact Or.inr ⟨u,Or.inl p⟩
      exact (before.not_gt (ord.out u p)).elim
    exact (before.not_gt (ord.lower u)).elim
  rcases lt_trichotomy t h with u|u|u
  · exact Or.inl u
  · rcases slots i l with p|p|p
    · exact Or.inr ⟨u,p⟩
    · exact (after.ne' (ord.exact u.symm p.symm)).elim
    exact (after.asymm (ord.back u.symm p)).elim
  exact (after.asymm (ord.upper u)).elim

end Barrier.Circle

