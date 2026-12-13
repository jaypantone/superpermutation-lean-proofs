import Triad.Span

/-! Every tree cut has a last reset or is in the initial segment. The
record indices in that segment, both seeds and one additional old entry
are distinct, including when the full sweep takes many turns of the clock. -/
namespace Barrier.Timeline
open Job
variable {K : Arity} {H n i j k l : ℕ} {f : ℕ → Job}

structure Seed (f : ℕ → Job) (i : ℕ) : Prop where
  two : 2 ≤ i
  reset : (f (i-1)).Reset
  first : (f (i-2)).op = 0
  level : (f (i-2)).d = (f (i-1)).d
  child : (f (i-2)).a = (f (i-1)).a
  homeD : (f (i-2)).g = (f (i-2)).d ∧ (f (i-2)).b = (f (i-2)).d
  homeC : (f (i-1)).g = (f (i-1)).d

structure Window (K : Arity) (H n : ℕ) (f : ℕ → Job) (i j : ℕ) : Prop
    extends Span K H n f i j where
  initial : i = 0 ∨ Seed f i

theorem Walk.seed (a : Walk K H n f) (root : (f 0).op=0)
    (jn : j < n) (r : (f j).Reset) : Seed f (j+1) := by
  have t : 0 < j := by
    by_contra bad
    have : j=0 := by omega
    rw [this] at r
    have := r.1
    omega
  have step := a.next (j-1) (by omega)
  rw [Nat.sub_add_cancel t] at step
  have v := step.rule
  have l := a.legal (j-1) (by omega)
  have := l.first
  have := l.last
  have := (a.legal j jn).last
  unfold Rule at v
  unfold Reset at r
  constructor
  · omega
  all_goals
    simp only [Reset,show j+1-2=j-1 by omega,show j+1-1=j by omega]
    omega

theorem Walk.has_window (a : Walk K H n f) (root : (f 0).op=0) (jn : j < n) :
    ∃ i, Window K H n f i j := by
  induction j with
  | zero => exact ⟨0,⟨a,Nat.le_refl _,jn,fun k x y => by omega⟩,Or.inl rfl⟩
  | succ j ih =>
    by_cases r : (f j).Reset
    · exact ⟨j+1,⟨a,Nat.le_refl _,jn,fun k x y => by omega⟩,Or.inr (a.seed root (by omega) r)⟩
    obtain ⟨i,b⟩ := ih (by omega)
    refine ⟨i,⟨a,Nat.le_succ_of_le b.lo,jn,?_⟩,b.initial⟩
    intro k lo hi
    by_cases e : k=j
    · rwa [e]
    exact b.clear k lo (by omega)

namespace Window

theorem early_level (a : Window K H n f i j) (ki : k < i) (ik : i ≤ k+3) :
    (f k).d ≤ (f i).d+2 := by
  have := a.hi
  have := a.lo
  rcases a.initial with e|e
  · omega
  have two := e.two
  have next := (a.walk.next (i-1) (by omega)).levels
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at next
  have d := e.level
  by_cases u : k=i-1
  · rw [u]; omega
  by_cases v : k=i-2
  · rw [v]; omega
  have y := (a.walk.next k (by omega)).levels
  rw [show k+1=i-2 by omega] at y
  omega

theorem short (a : Window K H n f i j) (ik : i ≤ k+3) (kl : k < l) (lj : l ≤ j)
    (same : (f k).d = (f l).d) : l ≤ k+20 := by
  by_cases u : l<i
  · omega
  by_cases b : k<i
  · have dur := (a.part (a:=i) (b:=l) (by omega) (by omega) lj).duration
    have := a.early_level b ik
    omega
  have dur := (a.part (a:=k) (b:=l) (by omega) (by omega) lj).duration
  omega

def indexAt (f : ℕ → Job) (time k : ℕ) := ((time+k)%64,(f k).d)

theorem separate (a : Window K H n f i j) (ik : i ≤ k+3) (kl : k < l) (lj : l ≤ j)
    (time : ℕ) : indexAt f time k ≠ indexAt f time l := by
  intro bad
  have d : (f k).d = (f l).d := congrArg Prod.snd bad
  have t : (time+k)%64 = (time+l)%64 := congrArg Prod.fst bad
  have := a.short ik kl lj d
  omega

end Window
end Barrier.Timeline
