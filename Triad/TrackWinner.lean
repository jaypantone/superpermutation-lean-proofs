import Triad.TrackMask

/-! Descending priority with masks. We use initial indexing from
zero, so the cost allowance on track i is i+1. -/
namespace Passage
section
variable {X ι : Type*} {test : X → ι → Option ι → Prop}
  [∀ x i j, Decidable (test x i j)] {x : X} {i : ι} {l r : List ι}

theorem winner_mem (h : winner test x l=some i) : i∈l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [winner] at h
    split at h
    · exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
    exact List.mem_cons_of_mem _ (ih h)

theorem wins_iff (a : i∉l) (b : i∉r) :
    winner test x (l++i::r)=some i ↔
      test x i (winner test x r) ∧ ∀ k∈l, ¬test x k (some i) := by
  refine ⟨?_,fun h => wins h.1 h.2⟩
  induction l with
  | nil =>
    intro h
    rw [List.nil_append,winner] at h
    split at h
    next ok => exact ⟨ok,by simp⟩
    exact (b (winner_mem h)).elim
  | cons k l ih =>
    intro h
    obtain ⟨ne,absent⟩ := not_or.mp (mt List.mem_cons.mpr a)
    rw [List.cons_append,winner] at h
    split at h
    · exact (ne (Option.some.inj h).symm).elim
    next e =>
      rw [h] at e
      obtain ⟨u,v⟩ := ih absent h
      exact ⟨u,fun s m => by rcases List.mem_cons.mp m with rfl|t; exact e; exact v _ t⟩
end
end Passage

namespace Barrier.Tracks.Policy
noncomputable section
open Passage
open scoped Classical
variable {α : ℕ → Type*} {ι : Type*} [Fintype ι] {P : Policy α ι} {X Y : Data α ι}
  {l r : List ℕ} {i : ℕ}

def chosen (P : Policy α ι) (X : Data α ι) (i : ℕ) (r : List ℕ) :=
  P.used X i (winner P.test X r)

theorem Shift.mask (s : P.Shift i X Y) (b : ∀ k∈r, i < k) :
    P.chosen X i r=P.chosen Y i r := by
  unfold chosen
  rw [later (x:=X) (y:=Y) (test:=P.test)
    (fun k m j => s.invariant k j (b k m).ne' (early j (b k m)))]
  exact s.equal _ _ (Or.inl rfl)

theorem priority (s : P.Shift i X Y) (a : ∀ k∈l, k < i) (b : ∀ k∈r, i < k)
    (win : winner P.test X (l++i::r)=some i)
    (accept : P.accept i (Y i) (P.chosen X i r)) :
    winner P.test Y (l++i::r)=some i := by
  obtain ⟨_,earlyNo⟩ := (wins_iff (fun e => (a i e).false) (fun e => (b i e).false)).mp win
  apply preserved _ earlyNo
  · exact fun k m j => s.invariant k j (b k m).ne' (early j (b k m))
  · exact fun k m => s.invariant k _ (a k m).ne (named i k)
  rw [test,← s.equal i _ (Or.inl rfl)]
  exact accept

end
end Barrier.Tracks.Policy

