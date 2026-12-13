import Triad.Predict

/-! Restoration of the data of one job. At a ready finish the old
readiness is deliberately left unknown. Equality of views means that
neither its own forecast nor any of the three-signal tests can notice. -/
namespace Barrier
noncomputable section
open scoped Classical

structure Sheet where
  grade : Grades
  mass : Mass

structure Equivalent (x z : Sheet) (g H : ℕ) : Prop where
  own : ∀ L, prediction x.grade g H L = prediction z.grade g H L
  toward : ∀ s, tests x.grade x.mass s H = tests z.grade z.mass s H

theorem Equivalent.ident (x : Sheet) (g H : ℕ) : Equivalent x x g H :=
  ⟨fun _ => rfl,fun _ => rfl⟩

/-- A probe reads only the summary and the lower inverse trials at a cut.
At height b itself no inverse information is assumed. -/
structure Probe (C : Type*) where
  y : Sheet
  g : ℕ
  b : ℕ
  inverse : C → ℕ → Prop
  oldGrade : C → ℕ → ℕ

namespace Probe
variable {C : Type*} {c : C} {p : Probe C} {H k : ℕ} {x : Sheet}

def locate (p : Probe C) (c : C) := seek p.g p.b (p.inverse c)

def restore (p : Probe C) (c : C) : Sheet :=
  let h := p.locate c
  ⟨if h < p.b then Function.update p.y.grade h (p.oldGrade c h) else p.y.grade,
    debit p.y.mass h⟩

structure Actual (p : Probe C) (c : C) (x : Sheet) (k H : ℕ) : Prop where
  incoming : Arrival p.y.grade x.grade p.g k H
  mass : MassEdit p.y.mass x.mass k
  post : p.b = barrier p.y.grade p.g H
  fail : ∀ i, p.g ≤ i → i < k → ¬p.inverse c i
  matched : k < p.b → p.inverse c k
  undo : k < p.b → p.oldGrade c k = x.grade k

theorem Actual.located (a : p.Actual c x k H) : p.locate c = k := by
  have l : k ≤ p.b := a.post.symm ▸ a.incoming.bounds.1
  apply le_antisymm
  · apply seek_le a.incoming.start
    rcases Nat.eq_or_lt_of_le l with e|e
    · exact Or.inr (ge_of_eq e)
    exact Or.inl (a.matched e)
  obtain ⟨u,v⟩ : p.g ≤ p.locate c ∧ (p.inverse c (p.locate c) ∨ p.b ≤ p.locate c) :=
    seek_spec _ _ _
  by_contra w
  have : ¬p.inverse c (p.locate c) := a.fail _ u (by omega)
  have := v.resolve_left this
  omega

theorem Actual.restore_below (a : p.Actual c x k H) (lt : k < p.b) :
    p.restore c = x := by
  have eq : Function.update p.y.grade k (p.oldGrade c k) = x.grade := by
    funext i
    by_cases d : i = k
    · subst i
      simpa only [Function.update_self] using a.undo lt
    rw [Function.update_of_ne d,a.incoming.same i d]
  unfold restore
  simp only [a.located,ite_eq_left lt,eq,← a.mass.undo]

theorem Actual.sound (a : p.Actual c x k H) :
    Equivalent x (p.restore c) p.g H := by
  have l : k ≤ p.b := a.post.symm ▸ a.incoming.bounds.1
  rcases Nat.eq_or_lt_of_le l with e|e
  · have kb := e.trans a.post
    have s := seed a.incoming a.mass kb
    unfold restore
    simp only [a.located,ite_eq_right (Nat.not_lt.mpr (ge_of_eq e))]
    rw [kb]
    exact ⟨s.1,s.2⟩
  rw [a.restore_below e]
  exact Equivalent.ident _ _ _

/-- All sections give the same restored view when start and end coincide.
Thus the two seeds can be read without reconstructing their commands. -/
theorem at_seed (e : p.g = p.b) (c d : C) : p.restore c = p.restore d := by
  have all (f : C) : p.locate f = p.b :=
    le_antisymm (seek_bound e.le _) (e ▸ (seek_spec p.g p.b (p.inverse f)).1)
  simp only [restore,all,ite_eq_right (Nat.lt_irrefl _)]

theorem Actual.sound_seed (a : p.Actual c x k H) (e : p.g = p.b) (d : C) :
    Equivalent x (p.restore d) p.g H := by
  rw [← at_seed e c d]
  exact a.sound

/-- Irrelevance of all unprobed inputs, including the matching section at
the barrier. This is a prefix statement and compares unrelated commands. -/
theorem congr {D : Type*} {r : Probe D} {d : D}
    (sy : p.y = r.y) (sg : p.g = r.g) (sb : p.b = r.b)
    (ok : ∀ i, p.g ≤ i → i < p.b → (p.inverse c i ↔ r.inverse d i))
    (undo : ∀ i, p.g ≤ i → i < p.b → p.inverse c i → p.oldGrade c i = r.oldGrade d i) :
    p.restore c = r.restore d := by
  have sl : p.locate c = r.locate d := by
    apply le_antisymm
    · obtain ⟨a,b⟩ : r.g ≤ r.locate d ∧ (r.inverse d (r.locate d) ∨ r.b ≤ r.locate d) :=
        seek_spec _ _ _
      refine seek_le (by omega) ?_
      by_cases h : r.locate d < p.b
      · exact Or.inl ((ok _ (by omega) h).mpr (b.resolve_right (by omega)))
      exact Or.inr (by omega)
    · obtain ⟨a,b⟩ : p.g ≤ p.locate c ∧ (p.inverse c (p.locate c) ∨ p.b ≤ p.locate c) :=
        seek_spec _ _ _
      refine seek_le (by omega) ?_
      by_cases h : p.locate c < p.b
      · exact Or.inl ((ok _ a h).mp (b.resolve_right (by omega)))
      exact Or.inr (by omega)
  unfold restore
  simp only [← sl,← sb,← sy]
  split
  · next h =>
      obtain ⟨a,b⟩ : p.g ≤ p.locate c ∧ (p.inverse c (p.locate c) ∨ p.b ≤ p.locate c) :=
        seek_spec _ _ _
      rw [undo _ a h (b.resolve_right (by omega))]
  · rfl

end Probe
end
end Barrier
