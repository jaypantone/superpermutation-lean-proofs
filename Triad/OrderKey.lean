import Mathlib.Data.Nat.Basic

/-! Chronological key. A larger height is a more significant digit.
The two components of each digit give the branch and the position with
respect to recursion. The assumption of finite support is unnecessary. -/
namespace Barrier.Timeline

structure Digit where
  child : ℕ
  slot : ℕ

def Digit.Lt (a b : Digit) :=
  a.child < b.child ∨ (a.child = b.child ∧ a.slot < b.slot)

theorem Digit.trans {a b c : Digit} (x : a.Lt b) (y : b.Lt c) : a.Lt c := by
  unfold Lt at *
  omega

theorem Digit.irrefl (a : Digit) : ¬a.Lt a := by
  unfold Lt
  omega

abbrev Key := ℕ → Digit
def Before (P Q : Key) := ∃ h, (P h).Lt (Q h) ∧ ∀ i, h < i → P i = Q i
def Agree (P Q : Key) (h : ℕ) := ∀ i, h ≤ i → P i = Q i

variable {P Q R : Key} {h : ℕ}

theorem Before.trans (x : Before P Q) (y : Before Q R) : Before P R := by
  obtain ⟨i,u,a⟩ := x
  obtain ⟨j,v,b⟩ := y
  rcases Nat.lt_trichotomy i j with ij|ij|ij
  · exact ⟨j,by rwa [a _ ij],fun l jl => (a _ (by omega)).trans (b _ jl)⟩
  · subst j
    exact ⟨i,Digit.trans u v,fun l il => (a _ il).trans (b _ il)⟩
  · exact ⟨i,by rwa [← b _ ij],fun l il => (a _ il).trans (b _ (by omega))⟩

theorem Before.irrefl : ¬Before P P := by
  rintro ⟨_,f,_⟩
  exact Digit.irrefl _ f

theorem Before.between (x : Before P Q) (y : Before Q R) (same : Agree P R h) :
    Agree P Q h := by
  obtain ⟨i,u,a⟩ := x
  obtain ⟨j,v,b⟩ := y
  suffices i < h from fun l hl => a _ (by omega)
  by_contra bad
  rcases Nat.lt_trichotomy i j with ij|ij|ij
  · rw [← a j ij,same _ (by omega)] at v
    exact Digit.irrefl _ v
  · subst j
    have t := Digit.trans u v
    rw [same _ (by omega)] at t
    exact Digit.irrefl _ t
  · rw [b i ij,same _ (by omega)] at u
    exact Digit.irrefl _ u

/-- Between consecutive indices a sequence advances in chronological order. -/
theorem chain {f : ℕ → Key} {i j : ℕ} (ij : i < j)
    (step : ∀ k, i ≤ k → k < j → Before (f k) (f (k+1))) :
    Before (f i) (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i
      exact step j (by omega) (by omega)
    exact (ih (by omega) (fun k a b => step k a (by omega))).trans
      (step j (by omega) (by omega))

end Barrier.Timeline
