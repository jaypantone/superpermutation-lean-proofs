import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-! The single-modulus erasure check. In each of the three columns
we store the first label, with zero denoting absence. -/
namespace Barrier.Gap
abbrev Hue := Fin 3
abbrev Heads := Hue → ℤ

def exempt (p : Heads) : ℤ :=
  if p 0 ≠ 0 then
    if p 1 ≠ 0 then p 0+p 1 else if p 2 ≠ 0 then p 0+p 2 else 0
  else if p 1 ≠ 0 ∧ p 2 ≠ 0 then p 1+p 2 else 0

def effect (p q : Heads) (x : ℤ) := x-exempt p+exempt q

variable {p q : Heads} {c : Hue} {x : ℤ}

theorem replacement (e : ∀ j, j≠c → p j=q j) (old : p c=x) (live : x≠0)
    (next : q c≠0) : effect p q x=x ∨ effect p q x=q c := by
  unfold effect exempt
  rcases (by decide : ∀ i : Hue, i=0 ∨ i=1 ∨ i=2) c with rfl|rfl|rfl
  · rw [old,e 1 (by decide),e 2 (by decide)]
    split_ifs <;> omega
  · rw [old,e 0 (by decide),e 2 (by decide)]
    split_ifs <;> omega
  rw [old,e 0 (by decide),e 1 (by decide)]
  split_ifs <;> omega

def signed (p : Heads) (d : ℤ) := ∃ j, p j≠0 ∧ (d=p j ∨ d= -p j)

theorem absent (e : ∀ j, j≠c → p j=q j) (old : p c=x) (live : x≠0)
    (none : q c=0) : effect p q x=x ∨ signed p (effect p q x) := by
  have h : ∀ u, u=x ∨ (p 0≠0 ∧ (u=p 0 ∨ u= -p 0)) ∨
      (p 1≠0 ∧ (u=p 1 ∨ u= -p 1)) ∨ (p 2≠0 ∧ (u=p 2 ∨ u= -p 2)) → u=x ∨ signed p u := by
    intro u z
    rcases z with w|w|w|w
    · exact Or.inl w
    · exact Or.inr ⟨0,w⟩
    · exact Or.inr ⟨1,w⟩
    · exact Or.inr ⟨2,w⟩
  apply h
  unfold effect exempt
  rcases (by decide : ∀ i : Hue, i=0 ∨ i=1 ∨ i=2) c with rfl|rfl|rfl
  · rw [old,← e 1 (by decide),← e 2 (by decide),none]
    split_ifs <;> omega
  · rw [old,← e 0 (by decide),← e 2 (by decide),none]
    split_ifs <;> omega
  rw [old,← e 0 (by decide),← e 1 (by decide),none]
  split_ifs <;> omega

end Barrier.Gap


