import Triad.Job

/-! All candidates of the next job are fresh with respect to the
consulted prefixes of the earlier jobs. This includes candidates below
its start. The proof uses logical order first, then forced ascent after
a barrier above home. -/
namespace Barrier.Timeline
open Job

structure Walk (K : Arity) (H n : ℕ) (f : ℕ → Job) : Prop where
  legal : ∀ j, j < n → Legal K H (f j)
  next : ∀ j, j+1 < n → Next K (f j) (f (j+1))

namespace Walk
variable {K : Arity} {H n i j k h t : ℕ} {f : ℕ → Job}

theorem logical (a : Walk K H n f) (ij : i < j) (jn : j < n) :
    Before (f i).home (f j).home :=
  chain (f:=fun k => (f k).home) ij (fun l _ lj => (a.next _ (by omega)).logical)

theorem segment (a : Walk K H n f) (_ij : i < j) (jn : j < n)
    (ih : (f i).d < h) (eq : Agree (f i).home (f j).home h)
    (ik : i < k) (kj : k < j) : (f k).d < h := by
  have e := (a.logical ik (by omega)).between (a.logical kj jn) eq
  by_contra h'
  have ge : h ≤ (f k).d := by omega
  have v := congrArg Digit.slot (e _ ge)
  have u : (f i).d < (f k).d := by omega
  simp only [Job.home,Job.key,u,ite_true,Nat.lt_irrefl,ite_false] at v
  exact slot_ne _ _ v.symm

theorem forced (a : Walk K H n f) (ij : i ≤ j) (jn : j < n)
    (hi : h ≤ (f i).b)
    (below : ∀ k, i ≤ k → k < j → (f k).d < h) :
    h ≤ (f j).b ∧ (f i).rank+(j-i) ≤ (f j).rank := by
  induction j with
  | zero =>
    have : i=0 := by omega
    subst i
    exact ⟨hi,by omega⟩
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      exact ⟨hi,by omega⟩
    obtain ⟨hb,rank⟩ := ih (by omega) (by omega) (fun k x y => below _ x (by omega))
    have low := below j (by omega) (by omega)
    obtain ⟨g,w⟩ := (a.next j jn).delayed (by omega)
    have gb := (a.legal _ jn).last
    omega

/-- This inequality uses no condition on the start height of the
later candidate. The only consultation requirement is on the first. -/
theorem fresh (a : Walk K H n f) (ij : i < j) (jn : j < n)
    (g : (f i).g ≤ h) (b : h ≤ (f i).b) :
    (f i).box h ≠ (f j).box t := by
  intro bad
  have eqh : h=t := congrArg Box.height bad
  subst t
  have de : (f i).d = (f j).d := congrArg Box.level bad
  have oe : (f i).op = (f j).op := congrArg Box.kind bad
  have addr (l : ℕ) (hl : h ≤ l) : (f i).addr l = (f j).addr l := by
    have eq := congrFun (congrArg Box.address bad) l
    have dl := Nat.le_trans (a.legal i (by omega)).first (Nat.le_trans g hl)
    simpa only [Job.box,hl,dl,← de,and_self,ite_true] using eq
  have e := (a.legal i (by omega)).first
  have agree : Agree (f i).home (f j).home h := by
    intro l hl
    simp only [Job.home,Job.key,Job.slot,Job.rank,de,oe,addr _ hl]
  by_cases same : (f i).d = h
  · obtain ⟨l,v,_⟩ := a.logical ij jn
    by_cases hl : h ≤ l
    · rw [agree l hl] at v
      exact Digit.irrefl _ v
    have il : ¬ (f i).d ≤ l := by omega
    have eq : (f i).home l = (f j).home l := by
      simp only [Job.home,Job.key,Job.slot,Job.rank,← de,oe,il,ite_false]
    rw [eq] at v
    exact Digit.irrefl _ v
  have ih : (f i).d < h := by omega
  have low (k : ℕ) (ik : i ≤ k) (kj : k < j) : (f k).d < h := by
    rcases Nat.eq_or_lt_of_le ik with eq|lt
    · rwa [← eq]
    exact a.segment ij jn ih agree lt kj
  obtain ⟨_,gt⟩ := a.forced (i:=i) (j:=j) (by omega) jn b low
  unfold Job.rank at gt
  omega

/-- All consulted positions are in strictly increasing physical order. -/
theorem ordered (a : Walk K H n f) (ij : i < j) (jn : j < n)
    (g : (f i).g ≤ h) (b : h ≤ (f i).b) (gj : (f j).g ≤ t) :
    Before ((f i).key h) ((f j).key t) := by
  have middle : Before ((f i).key (f i).b) ((f j).key (f j).g) := by
    clear gj
    induction j with
    | zero => omega
    | succ j ih =>
      have e := (a.next j jn).physical (a.legal j (by omega))
      by_cases same : i=j
      · subst i; exact e
      have prev := ih (by omega) (by omega)
      have l := a.legal j (by omega)
      rcases Nat.eq_or_lt_of_le l.last with u|u
      · rw [u] at prev
        exact prev.trans e
      exact (prev.trans (increasing l.first u)).trans e
  have u : Before ((f i).key h) ((f j).key (f j).g) := by
    rcases Nat.eq_or_lt_of_le b with e|e
    · rwa [e]
    exact (increasing (Nat.le_trans (a.legal _ (by omega)).first g) e).trans middle
  rcases Nat.eq_or_lt_of_le gj with e|e
  · rwa [← e]
  exact u.trans (increasing (a.legal _ jn).first e)

end Walk
end Barrier.Timeline
