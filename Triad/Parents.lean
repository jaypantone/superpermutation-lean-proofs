import Triad.Window

/-! Keeping the terminal child index on every return box distinguishes
unused forecasts from later real uses of the same ancestor bank. -/
namespace Barrier.Timeline
open Job

variable {K : Arity} {H n i j k l : ℕ} {f : ℕ → Job}
variable {p q u : Job}

/-- The local child index never decreases on one level of an ascending
segment. If its parent is reached on the original branch, the return
index must strictly exceed the original local child index. -/
structure Climb (p q : Job) : Prop where
  base : q.d = p.d → p.a ≤ q.a ∧ p.addr (p.d+1) = q.addr (p.d+1)
  upper : q.d = p.d+1 → p.addr (p.d+1) ≤ q.a ∧
    (p.addr (p.d+1) = q.a → 2 ≤ q.op ∧ (q.op=2 → p.a < q.r))

theorem Climb.step (a : Climb p q) (e : Next K q u) (pq : p.d ≤ q.d) (qu : q.d ≤ u.d) :
    Climb p u := by
  have b := a.base
  have c := a.upper
  have r := e.rule
  unfold Rule at r
  constructor
  · intro d
    obtain ⟨x,y⟩ := b (by omega)
    exact ⟨by omega,y.trans (e.above _ (by omega))⟩
  · intro d
    by_cases same : q.d = p.d
    · obtain ⟨x,y⟩ := b same
      have eq : p.addr (p.d+1) = u.a := by
        rw [y,e.above _ (by omega),Job.a,d]
      exact ⟨by omega,fun _ => ⟨by omega,by omega⟩⟩
    have v := c (by omega)
    exact ⟨by omega,fun _ => ⟨by omega,by omega⟩⟩

theorem Span.climb (s : Span K H n f i j) : Climb (f i) (f j) := by
  have refl (p : Job) : Climb p p := ⟨fun _ => ⟨by omega,rfl⟩,fun h => by omega⟩
  induction j with
  | zero =>
    have e := Nat.eq_zero_of_le_zero s.lo
    subst i
    exact refl _
  | succ j ih =>
    have := s.lo
    by_cases eq : i = j+1
    · subst i; exact refl _
    have b := s.part (a:=i) (b:=j) (by omega) (by omega) (by omega)
    exact (ih b).step (s.walk.next j s.hi) b.mono.1
      (s.part (a:=j) (b:=j+1) (by omega) (by omega) (by omega)).mono.1

theorem Span.later (s : Span K H n f i j)
    (d : (f j).d=(f i).d) (a : (f j).a=(f i).a) : (f i).op ≤ (f j).op := by
  rcases Nat.eq_or_lt_of_le s.lo with e|e
  · rw [e]
  have := s.ordered e d.symm
  simp only [Digit.Lt,term] at this
  omega

theorem Job.Next.parent_branch (e : Next K p q) (d : q.d=p.d+1) :
    p.addr (p.d+1) = q.a := by
  rw [e.above _ (Or.inl (by omega)),Job.a,d]

/-- In a nonempty child traversal, every eventual return to this same
edge has terminal number at least one. -/
theorem descent_returns (down : Next K p (f i)) (lower : (f i).d+1=p.d)
    (s : Span K H n f i j) (d : (f j).d=p.d) (a : (f j).a=p.a) :
    2 ≤ (f j).op ∧ ((f j).op=2 → 0 < (f j).r) := by
  have eq : (f i).addr ((f i).d+1) = (f j).a := by
    rw [lower,← down.above p.d (Or.inr (by omega)),a,Job.a]
  have u := (s.climb.upper (by omega)).2 eq
  exact ⟨u.1,fun h => Nat.lt_of_le_of_lt (Nat.zero_le _) (u.2 h)⟩

theorem Window.seed_return (w : Window K H n f i j) (seed : Seed f i)
    (d : (f j).d=(f (i-1)).d) (a : (f j).a=(f (i-1)).a) : 2 ≤ (f j).op := by
  have two := seed.two
  have := w.hi
  have := w.lo
  have e := w.walk.next (i-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at e
  have r := e.rule
  unfold Rule at r
  have h := seed.reset.1
  by_cases same : (f i).d=(f (i-1)).d
  · have u := w.toSpan.later (by omega) (by omega)
    omega
  exact (descent_returns e (by omega) w.toSpan d a).1

theorem Window.different_role (w : Window K H n f i j) (seedrange : i ≤ k+2)
    (kl : k < l) (lj : l ≤ j)
    (d : (f k).d = (f l).d) (a : (f k).a = (f l).a) (t : (f k).op = (f l).op) :
    False := by
  by_cases ik : i ≤ k
  · have ht := (w.part ik (Nat.le_of_lt kl) lj).ordered kl d
    simp only [Digit.Lt,term] at ht
    omega
  rcases w.initial with base|seed
  · omega
  have := seed.two
  have := seed.reset.1
  have := seed.first
  have := seed.level
  have := seed.child
  have k' : (f k).d=(f (i-1)).d ∧ (f k).a=(f (i-1)).a ∧ (f k).op<2 := by
    rcases show k=i-2 ∨ k=i-1 by omega with h|h <;> rw [h] <;> omega
  have il : i ≤ l := by
    by_contra bad
    have kk : k=i-2 := by omega
    have ll : l=i-1 := by omega
    rw [kk,ll] at t
    omega
  have wl : Window K H n f i l := ⟨w.part (Nat.le_refl _) il lj,w.initial⟩
  have := wl.seed_return seed (by omega) (by omega)
  omega

theorem Window.fresh (w : Window K H n f i j) (seedrange : i ≤ k+2)
    (kl : k < l) (lj : l ≤ j) (h1 h2 : ℕ) :
    (f k).box h1 ≠ (f l).box h2 := by
  intro eq
  exact w.different_role seedrange kl lj (congrArg Box.level eq)
    (congrArg Box.child eq) (congrArg Box.kind eq)

end Barrier.Timeline
