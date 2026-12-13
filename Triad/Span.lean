import Triad.Fresh

/-! A rank strictly increasing between resets, including the cases of
suppressed descent and a delayed return from an enabled child. -/
namespace Barrier.Timeline
open Job

namespace Job

def index (p : Job) :=
  if p.op=0 then 2 else
  if p.op=1 then 3 else
  if p.op=2 then (if p.d < p.g ∧ p.r=0 then 4 else 0) else
  if p.d < p.g then 5 else 1

def heightRank (p : Job) := 6*p.d+p.index

theorem index_lt (p : Job) : p.index < 6 := by
  unfold index
  split_ifs <;> decide

def term (p : Job) : Digit := ⟨p.a,p.op⟩

variable {K : Arity} {p q : Job} {H : ℕ}

theorem Next.same_level (e : Next K p q) (x : p.d = q.d) :
    p.term.Lt q.term := by
  have r := e.rule
  unfold Rule at r
  simp only [term,Digit.Lt]
  omega

theorem Next.index_inc (e : Next K p q) (x : Legal K H p) (nr : ¬p.Reset)
    (eq : p.d = q.d) : p.index < q.index := by
  have u := e.rule
  unfold Rule at u
  have v := x.first
  have w := x.last
  unfold Reset at nr
  unfold index
  split_ifs <;> omega

theorem Next.ranked (e : Next K p q) (x : Legal K H p) (nr : ¬p.Reset) :
    p.heightRank < q.heightRank := by
  unfold heightRank
  have := p.index_lt
  rcases Nat.eq_or_lt_of_le (e.monotone x nr).1 with h|h
  · have := e.index_inc x nr h
    omega
  omega

end Job

variable {K : Arity} {H n i j k : ℕ} {f : ℕ → Job}

structure Span (K : Arity) (H n : ℕ) (f : ℕ → Job) (i j : ℕ) : Prop where
  walk : Walk K H n f
  lo : i ≤ j
  hi : j < n
  clear : ∀ l, i ≤ l → l < j → ¬(f l).Reset

namespace Span

theorem part (s : Span K H n f i j) {a b : ℕ} (ia : i ≤ a) (ab : a ≤ b) (bj : b ≤ j) :
    Span K H n f a b :=
  ⟨s.walk,ab,Nat.lt_of_le_of_lt bj s.hi,fun l x y => s.clear l (by omega) (by omega)⟩

theorem mono (s : Span K H n f i j) :
    (f i).d ≤ (f j).d ∧ (f i).g ≤ (f j).g ∧
    (f i).heightRank+(j-i) ≤ (f j).heightRank := by
  induction j with
  | zero =>
    have : i=0 := Nat.eq_zero_of_le_zero s.lo
    subst i
    exact ⟨by omega,by omega,by omega⟩
  | succ j ih =>
    have le := s.lo
    by_cases e : i=j+1
    · subst i
      exact ⟨by omega,by omega,by omega⟩
    obtain ⟨x,y,z⟩ := ih (s.part (Nat.le_refl _) (by omega) (by omega))
    have st := s.walk.next j s.hi
    have law := s.walk.legal j (Nat.lt_trans (Nat.lt_succ_self _) s.hi)
    have nr := s.clear j (by omega) (by omega)
    have := law.last
    have := st.monotone law nr
    have := st.ranked law nr
    omega

theorem barrier_le (s : Span K H n f i j) (ij : i < j) : (f i).b ≤ (f j).g := by
  have n' := s.hi
  have e := s.walk.next i (by omega)
  have u := e.monotone (s.walk.legal i (by omega)) (s.clear i (by omega) ij)
  have v := (s.part (a:=i+1) (b:=j) (by omega) ij (by omega)).mono
  omega

theorem ordered (s : Span K H n f i j) (ij : i < j) (eq : (f i).d = (f j).d) :
    (f i).term.Lt (f j).term := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := s.walk.next j s.hi
    have left := s.part (a:=i) (b:=j) (by omega) (by omega) (by omega)
    have x := left.mono
    have y := (s.part (a:=j) (b:=j+1) (by omega) (by omega) (by omega)).mono
    have u := e.same_level (by omega)
    by_cases h : i=j
    · subst i; exact u
    exact Digit.trans (ih left (by omega) (by omega)) u

theorem different (s : Span K H n f i j) (ij : i < j) (h k : ℕ) :
    (f i).box h ≠ (f j).box k := by
  intro bad
  have d : (f i).d=(f j).d := congrArg Box.level bad
  have c : (f i).a=(f j).a := congrArg Box.child bad
  have o : (f i).op=(f j).op := congrArg Box.kind bad
  have e := s.ordered ij d
  simp only [Digit.Lt,term] at e
  omega

theorem duration (s : Span K H n f i j) :
    j ≤ i+6*((f j).d-(f i).d)+5 := by
  have e := s.mono
  unfold heightRank at e
  have u := (f j).index_lt
  have := s.lo
  omega

end Span
end Barrier.Timeline
