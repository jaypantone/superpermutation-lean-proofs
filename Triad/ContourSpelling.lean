import Triad.ClosedFamily
import Triad.AssemblyCost

/-! Spell a closed list and retain the common head and tail. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Transport

variable {α : Type} {r t : Row α} {u rs : Rows α} {x y : List α} {h j : ℕ}

def Shows (rs : Rows α) (x : List α) := ∀ r∈rs, ∀ p, r.Assigned p → p.IsInfix x

def Spells (rs : Rows α) (n : ℕ) := ∃ x, Shows rs x ∧ x.length ≤ n

def fee (h : ℕ) (rs : Rows α) := (h+4)*(rs.map Row.visible).sum+rs.length

def sizes (h : ℕ) (rs : Rows α) :=
  ∀ r∈rs, 1≤r.visible ∧ r.base.length=h+2

theorem loop (p : RowTrailCompatible r (u++[t])) :
    RowTrailCompatible r u ∧ (u.getLastD r).Compatible t := by
  induction u generalizing r with
  | nil => exact ⟨trivial,p.1⟩
  | cons a u ih =>
    obtain ⟨g,v⟩ := ih p.2
    exact ⟨⟨p.1,g⟩,by rw [List.getLastD_cons];exact v⟩

theorem word_last (r : Row α) (u : Rows α) :
    (u.map Row.word).getLastD r.word=(u.getLastD r).word := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,List.getLastD_cons,List.getLastD_cons,ih]

theorem last_member (r : Row α) (u : Rows α) : u.getLastD r ∈ r::u := by
  induction u generalizing r with
  | nil => exact List.mem_cons_self
  | cons a u ih => rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih a)

theorem spell_loop (c : ClosedTrail (r::u)) (ok : sizes h (r::u)) (l : 1≤h) :
    ∃ x, Shows (r::u) x ∧ x.length=fee h (r::u)+h ∧ r.head.IsPrefix x ∧ r.head.IsSuffix x := by
  have cl := c.2
  change ∀ a∈(r::u).zip (rot (r::u) 1), a.1.Compatible a.2 at cl
  rw [rot_cons_one] at cl
  obtain ⟨e,d⟩ := loop ((rowTrailCompatible_loop_iff_zip _ _ _).mpr cl)
  have a (t) (m : t∈r::u) : 1≤t.visible ∧ t.base.length+1=h+3 := by
    obtain ⟨v,b⟩ := ok _ m
    exact ⟨v,by omega⟩
  have n : 4≤h+3 := by omega
  obtain ⟨len,w⟩ := rowTrail_spelling_spec n e a
  refine ⟨_,w,?_,r.head_prefix_word.trans (prefix_overlapTrail _ _ _),?_⟩
  · unfold fee
    rw [len,show h+3+1=h+4 by omega]
    omega
  have z := suffix_overlapTrail (rowTrail_overlapCompatible n e a)
  rw [word_last] at z
  have q := ok _ (last_member r u)
  change (u.getLastD r).tail=r.head at d
  rw [← d]
  exact ((u.getLastD r).tail_suffix_word q.1 (by omega)).trans z

theorem one_cost (c : ClosedTrail rs) (ok : sizes h rs) (l : 1≤h) :
    Spells rs (fee h rs+h) := by
  cases rs with
  | nil => exact (c.1 rfl).elim
  | cons r u =>
    obtain ⟨_,a,b,_,_⟩ := spell_loop c ok l
    exact ⟨_,a,le_of_eq b⟩

end Barrier.Assemble

