import Triad.Together

/-! Assign a consecutive interval of positions in the given word
to each track. All indices outside these intervals are anchors. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {α : Type} {a : List α} {x o : α} {n i j g S L A T D t M : ℕ}

abbrev Name (n L i : ℕ) := Fin (max 1 (amount n L i))

def assigned (a : List α) (L T i : ℕ) (x : α) :=
  i<T ∧ spent a.length L i≤a.idxOf x ∧ a.idxOf x<spent a.length L (i+1)

def holds (a : List α) (L T i : ℕ) (x : α) := decide (assigned a L T i x)
def fixedLetter (a : List α) (L T : ℕ) (x : α) := decide (spent a.length L T≤a.idxOf x)

theorem holds_iff : holds a L T i x=true ↔ assigned a L T i x := decide_eq_true_iff
theorem fixed_iff : fixedLetter a L T x=true ↔ spent a.length L T≤a.idxOf x := decide_eq_true_iff

def position (a : List α) (L T i : ℕ) (x : α) : Name a.length L i :=
  if t : assigned a L T i x then ⟨a.idxOf x-spent a.length L i, by
    obtain ⟨_,u,v⟩ := t
    rw [spent_succ] at v
    omega⟩ else ⟨0,by omega⟩

theorem assigned_end (t : assigned a L T i x) : a.idxOf x<spent a.length L T :=
  t.2.2.trans_le (spent_mono _ _ t.1)

theorem separate (t : assigned a L T i x) (v : assigned a L T j x) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (t.2.2.not_ge ((spent_mono _ _ h).trans v.2.1)).elim
  · exact h
  exact (v.2.2.not_ge ((spent_mono _ _ h).trans t.2.1)).elim

theorem locate (h : a.idxOf x<spent a.length L T) :
    ∃ i<T, holds a L T i x=true := by
  induction T with
  | zero => simp [spent] at h
  | succ j ih =>
    by_cases q : a.idxOf x<spent a.length L j
    · obtain ⟨i,u,t⟩ := ih q
      exact ⟨i,by omega,holds_iff.mpr ⟨by omega,(holds_iff.mp t).2⟩⟩
    exact ⟨j,by omega,holds_iff.mpr ⟨by omega,not_lt.mp q,h⟩⟩

def trackFleet (o : α) (l : spent a.length L T<a.length) : Fleet α (Name a.length L) where
  count := T
  anchor := fixedLetter a L T
  belongs := holds a L T
  name := position a L T
  letter i y := a.getD (spent a.length L i+y.val) o
  read i x p := by
    have t := holds_iff.mp p
    have q := (assigned_end t).trans l
    rw [position,dite_eq_left t]
    dsimp only
    rw [Nat.add_sub_of_le t.2.1,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem q]
    exact List.getElem_idxOf q
  single i j ne x p := by
    apply Bool.eq_false_iff.mpr
    exact fun q => ne (separate (holds_iff.mp p) (holds_iff.mp q))
  cover x h := locate (lt_of_not_ge (mt fixed_iff.mpr (by rw [h];decide)))
  away i x h := Bool.eq_false_iff.mpr
    (fun t => (assigned_end (holds_iff.mp h)).not_ge (fixed_iff.mp t))

end
end Barrier.Lift.Growth

