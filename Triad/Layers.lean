import Triad.Suffix

/-! Successive ternary digits. A path is the sequence of tapes seen by an
actual mobile tag. Changing a digit may change all deeper tapes. -/
namespace Triad
noncomputable section
open Classical

abbrev Tag (s : ℕ) := Fin s → Color
abbrev Path (s t : ℕ) := Fin s → Tape t
abbrev Slot (s t : ℕ) := Fin s × Fin t

variable {s t : ℕ} {x y : Tag s} {w v : Path s t} {i j : Slot s t}

def Earlier (i j : Slot s t) : Prop :=
  i.1 < j.1 ∨ (i.1 = j.1 ∧ i.2 < j.2)

def Passed (w : Path s t) (x : Tag s) (l : Fin s) : Prop :=
  ∀ r : Fin s, r < l → w r ∈ missed t (x r)

def Forward (w : Path s t) (x : Tag s) (i : Slot s t) : Prop :=
  Passed w x i.1 ∧ Left (w i.1) (x i.1) i.2

def Back (w : Path s t) (x : Tag s) (i : Slot s t) : Prop :=
  Passed w x i.1 ∧ Right (w i.1) (x i.1) i.2

structure Jump (w : Path s t) (x : Tag s) (v : Path s t) (y : Tag s) (i : Slot s t) : Prop where
  past : ∀ l, l < i.1 → w l = v l ∧ x l = y l
  digit : y i.1 = up (x i.1)
  edge : Switch (w i.1) (v i.1) (x i.1) i.2

theorem Forward.unique (a : Forward w x i) (b : Forward w x j) : i = j := by
  have h : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with l|l|l
    · exact (missed_iff.mp (b.1 i.1 l) ⟨_,a.2⟩).elim
    · exact l
    · exact (missed_iff.mp (a.1 j.1 l) ⟨_,b.2⟩).elim
  have h' := a.2
  rw [h] at h'
  exact Prod.ext h (h'.unique b.2)

theorem Back.unique (a : Back w x i) (b : Back w x j) : i = j := by
  have h : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with l|l|l
    · exact (missed_reverse.mp (b.1 i.1 l) ⟨_,a.2⟩).elim
    · exact l
    · exact (missed_reverse.mp (a.1 j.1 l) ⟨_,b.2⟩).elim
  have h' := a.2
  rw [h] at h'
  exact Prod.ext h (h'.unique b.2)

theorem Forward.other (a : Forward w x i) : ∃ j, Back w x j := by
  have g := right_exists.mpr (left_exists.mp ⟨_,a.2⟩)
  obtain ⟨k,b⟩ := g
  exact ⟨(i.1,k),a.1,b⟩

theorem path_used : (∃ i, Forward w x i) ↔ ∃ i, Back w x i := by
  refine ⟨fun ⟨_,a⟩ => a.other,?_⟩
  rintro ⟨i,a⟩
  obtain ⟨k,b⟩ := left_exists.mpr (right_exists.mp ⟨_,a.2⟩)
  exact ⟨(i.1,k),a.1,b⟩

namespace Jump
theorem skip (e : Jump w x v y i) (l : Fin s) (h : l ≤ i.1) :
    Passed w x l ↔ Passed v y l := by
  unfold Passed
  apply forall_congr'
  intro r
  apply forall_congr'
  intro g
  obtain ⟨u,a⟩ := e.past r (lt_of_lt_of_le g h)
  rw [u,a]

theorem chosen (e : Jump w x v y i) :
    Forward w x i ↔ Back v y i := by
  rw [Forward,Back,e.skip _ le_rfl,e.digit,e.edge.chosen]

theorem no_block (e : Jump w x v y i) (b : Back v y j) (lt : Earlier j i) :
    ∃ k, Forward w x k ∧ Earlier k i := by
  rcases lt with h|⟨h,l⟩
  · have f := b.2
    obtain ⟨u,a⟩ := e.past _ h
    rw [← u,← a] at f
    obtain ⟨z,q⟩ := left_exists.mpr (right_exists.mp ⟨_,f⟩)
    exact ⟨(j.1,z),⟨(e.skip _ h.le).mpr b.1,q⟩,Or.inl h⟩
  · obtain ⟨past,f⟩ := b
    rw [h,e.digit] at f
    rw [h] at past
    obtain ⟨k,a,u⟩ := Triad.no_block e.edge f l
    exact ⟨(i.1,k),⟨(e.skip _ le_rfl).mpr past,a⟩,Or.inr ⟨rfl,u⟩⟩
end Jump

end
end Triad
