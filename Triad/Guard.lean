import Mathlib.Data.Nat.Find

/-! The stopping height and the two versions of a forecast. Indices are
natural numbers and arrays can have arbitrary values beyond the last box.
The upper cutoff is always included as a sentinel. -/
namespace Barrier

abbrev Grades := ℕ → ℕ

structure Edit (y x : Grades) (h : ℕ) : Prop where
  same : ∀ i, i ≠ h → x i = y i
  down : y h ≤ x h + 1
  up : x h ≤ y h + 1

structure Arrival (y x : Grades) (g h H : ℕ) : Prop extends Edit y x h where
  start : g ≤ h
  stop : h ≤ H
  failed : ∀ i, g ≤ i → i < h → x i = 0
  top : 7 ≤ y H

def Weak (r : ℕ) := 2 ≤ r ∧ r ≤ 4

private theorem exists_pos (g H : ℕ) (p : ℕ → Prop) :
    ∃ j, g ≤ j ∧ (p j ∨ H ≤ j) :=
  ⟨max g H,le_max_left _ _,Or.inr (le_max_right _ _)⟩

open scoped Classical
noncomputable def seek (g H : ℕ) (p : ℕ → Prop) :=
  Nat.find (exists_pos g H p)

variable {g h H k r t : ℕ} {x y z : Grades} {p q : ℕ → Prop}

theorem seek_spec (g H : ℕ) (p : ℕ → Prop) :
    g ≤ seek g H p ∧ (p (seek g H p) ∨ H ≤ seek g H p) :=
  Nat.find_spec (exists_pos g H p)

theorem seek_le (hp : g ≤ h) (ok : p h ∨ H ≤ h) : seek g H p ≤ h :=
  Nat.find_min' (exists_pos g H p) ⟨hp,ok⟩

theorem seek_bound (hh : g ≤ H) (p : ℕ → Prop) : seek g H p ≤ H :=
  seek_le hh (Or.inr le_rfl)

theorem seek_hit (hh : g ≤ H) (hp : p H) : p (seek g H p) := by
  rcases (seek_spec g H p).2 with a|a
  · exact a
  rw [le_antisymm (seek_bound hh p) a]
  exact hp

theorem seek_congr (hh : g ≤ H)
    (e : ∀ i, g ≤ i → i ≤ H → (p i ↔ q i)) : seek g H p = seek g H q := by
  obtain ⟨a,b⟩ := seek_spec g H p
  obtain ⟨c,d⟩ := seek_spec g H q
  exact le_antisymm
    (seek_le c (d.imp_left (e _ c (seek_bound hh q)).mpr))
    (seek_le a (b.imp_left (e _ a (seek_bound hh p)).mp))

noncomputable def hit (x : Grades) (g H r : ℕ) := seek g H (fun i => r ≤ x i)

noncomputable def barrier (x : Grades) (g H : ℕ) := hit x g H 6

noncomputable def forecast (x : Grades) (g H r : ℕ) (bit : Prop) :=
  seek g H (fun i => if i = hit x g H r then bit else 6 ≤ x i)

theorem hit_congr (gh : g ≤ H) (e : ∀ i, g ≤ i → i ≤ H → (r ≤ x i ↔ r ≤ y i)) :
    hit x g H r = hit y g H r :=
  seek_congr gh e

theorem hit_at (gh : g ≤ H) (ok : r ≤ x H) : r ≤ x (hit x g H r) :=
  seek_hit (p := fun i => r ≤ x i) gh ok

theorem hit_after (_gh : g ≤ h) (hh : h ≤ H) (nf : ∀ i, g ≤ i → i < h → x i < r) :
    h ≤ hit x g H r := by
  by_contra lt
  have u : hit x g H r < h := Nat.lt_of_not_ge lt
  obtain ⟨v,w⟩ : g ≤ hit x g H r ∧ (r ≤ x (hit x g H r) ∨ H ≤ hit x g H r) :=
    seek_spec _ _ _
  have z' := nf _ v u
  omega

theorem Edit.close (a : Edit y x h) (i : ℕ) :
    y i ≤ x i + 1 ∧ x i ≤ y i + 1 := by
  by_cases e : i = h
  · subst i; exact ⟨a.down,a.up⟩
  rw [a.same _ e]
  omega

theorem Arrival.bounds (a : Arrival y x g h H) :
    h ≤ barrier y g H ∧ barrier y g H ≤ H ∧ 6 ≤ y (barrier y g H) := by
  have gh := Nat.le_trans a.start a.stop
  refine ⟨hit_after a.start a.stop ?_,seek_bound gh _,hit_at gh (by have := a.top; omega)⟩
  intro i gi ih
  rw [← a.same i (by omega),a.failed _ gi ih]
  decide

theorem Arrival.pre_hit (a : Arrival y x g h H) (hr : Weak r) :
    h ≤ hit x g H r := by
  apply hit_after a.start a.stop
  intro i gi ih
  rw [a.failed _ gi ih]
  exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hr.1

/-- Holding the true post-bit at the first weak test reproduces the
actual barrier whenever the edit preserves that weak bit. -/
theorem Arrival.align (a : Arrival y x g h H) (hr : Weak r) (e : r ≤ x h ↔ r ≤ y h) :
    forecast x g H r (6 ≤ y (hit y g H r)) = barrier y g H := by
  have gh := Nat.le_trans a.start a.stop
  have eq : hit x g H r = hit y g H r := by
    refine hit_congr gh (fun i _ _ => ?_)
    by_cases u : i = h
    · rwa [u]
    rw [a.same _ u]
  unfold forecast
  refine seek_congr gh (fun i _ _ => ?_)
  split
  · next b => rw [b,eq]
  · next b =>
      by_cases f : i = h
      · subst i
        have j : ¬ r ≤ x h := fun v =>
          b (le_antisymm (a.pre_hit hr) (seek_le a.start (Or.inl v)))
        have := hr.2
        omega
      rw [a.same _ f]

theorem common_weak (a : Edit y x h) (b : Edit y z k) :
    ∃ r, Weak r ∧ (r ≤ x h ↔ r ≤ y h) ∧ (r ≤ z k ↔ r ≤ y k) := by
  have u := a.close h
  have v := b.close k
  by_cases p : (2 ≤ x h ↔ 2 ≤ y h) ∧ (2 ≤ z k ↔ 2 ≤ y k)
  · exact ⟨2,by unfold Weak; omega,p⟩
  by_cases q : (3 ≤ x h ↔ 3 ≤ y h) ∧ (3 ≤ z k ↔ 3 ≤ y k)
  · exact ⟨3,by unfold Weak; omega,q⟩
  exact ⟨4,by unfold Weak; omega,by omega⟩

theorem aligned (a : Arrival y x g h H) (b : Arrival y z g k H) :
    ∃ r bit, Weak r ∧ forecast x g H r bit = barrier y g H ∧
      forecast z g H r bit = barrier y g H := by
  obtain ⟨r,hr,ex,ez⟩ := common_weak a.toEdit b.toEdit
  exact ⟨r,_,hr,a.align hr ex,b.align hr ez⟩

end Barrier
