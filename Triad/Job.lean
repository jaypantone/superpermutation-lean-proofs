import Triad.OrderKey

/-! Table 1, with kinds 0=D, 1=C, 2=U and 3=S. The step relation records
both the barrier-driven control flow and the branch address preserved
above each step. Unused coordinates of the address are immaterial. -/
namespace Barrier.Timeline

structure Job where
  d : ℕ
  op : ℕ
  r : ℕ
  g : ℕ
  b : ℕ
  addr : ℕ → ℕ

namespace Job

def a (p : Job) := p.addr p.d
def rank (p : Job) := 4*p.d+p.op
def Reset (p : Job) := p.op=1 ∧ p.b=p.d

def slot (p : Job) (h : ℕ) :=
  if p.d = h ∧ p.op < 2 then p.op else 3+p.rank

def key (p : Job) (h : ℕ) : Key := fun i =>
  ⟨if h ≤ i then p.addr i else 0,if h < i then 2 else p.slot h⟩

def home (p : Job) := p.key p.d

/-- The address part of a box drops all lower ancestry, retaining its
level and kind, the local branch and the child terminal at a return. -/
structure Box where
  height : ℕ
  address : ℕ → ℕ
  level : ℕ
  kind : ℕ
  child : ℕ
  terminal : ℕ

def box (p : Job) (h : ℕ) : Box :=
  ⟨h,fun i => if h ≤ i ∧ p.d ≤ i then p.addr i else 0,
    p.d,p.op,p.a,if p.op=2 then p.r else 0⟩

abbrev Arity := ℕ → ℕ

structure Legal (K : Arity) (H : ℕ) (p : Job) : Prop where
  level : 1 ≤ p.d
  first : p.d ≤ p.g
  last : p.g ≤ p.b
  high : p.b ≤ H
  kind : p.op ≤ 3
  child : p.a < K p.d

def Rule (K : Arity) (p q : Job) : Prop :=
  (p.op=0 ∧ q.op=1 ∧ q.d=p.d ∧ q.a=p.a ∧ q.g=p.b) ∨
  (p.op=1 ∧ p.b=p.d ∧ 1<p.d ∧ q.op=0 ∧ q.d+1=p.d ∧ q.a=0 ∧ q.g=q.d) ∨
  (p.op=1 ∧ (p.d<p.b ∨ p.d=1) ∧ q.op=2 ∧ q.d=p.d ∧ q.a=p.a ∧ q.r=0 ∧ q.g=p.b) ∨
  (p.op=2 ∧ q.op=3 ∧ q.d=p.d ∧ q.a=p.a ∧ q.g=p.b) ∨
  (p.op=3 ∧ p.b=p.d ∧ p.a+1<K p.d ∧ q.op=0 ∧ q.d=p.d ∧ q.a=p.a+1 ∧ q.g=p.d) ∨
  (p.op=3 ∧ (p.d<p.b ∨ p.a+1=K p.d) ∧ q.op=2 ∧ q.d=p.d+1 ∧
    q.r=p.a+1 ∧ q.g=max p.b q.d)

structure Next (K : Arity) (p q : Job) : Prop where
  rule : Rule K p q
  above : ∀ i, p.d < i ∨ q.d < i → p.addr i = q.addr i

variable {K : Arity} {p q : Job} {H h k : ℕ}

theorem slot_ne (p : Job) (h : ℕ) : p.slot h ≠ 2 := by
  unfold slot
  split <;> omega

theorem increasing (dl : p.d ≤ h) (hk : h < k) :
    Before (p.key h) (p.key k) := by
  refine ⟨k,?_,?_⟩
  · unfold key Digit.Lt slot
    simp only [hk,ite_true,Nat.lt_irrefl,ite_false,Nat.le_refl,Nat.le_of_lt hk]
    simp only [true_and,false_or]
    split_ifs <;> omega
  intro i ki
  simp only [key,ki,show h < i by omega,show k ≤ i by omega,show h ≤ i by omega,ite_true]

theorem Next.levels (e : Next K p q) : p.d ≤ q.d+1 ∧ q.d ≤ p.d+1 := by
  have := e.rule
  unfold Rule at this
  omega

theorem Next.monotone (e : Next K p q) (x : Legal K H p) (r : ¬p.Reset) :
    p.d ≤ q.d ∧ p.b ≤ q.g := by
  have := e.rule
  unfold Rule at this
  unfold Reset at r
  have := x.last
  omega

theorem Next.delayed (e : Next K p q) (lt : p.d < p.b) :
    p.b ≤ q.g ∧ p.rank < q.rank := by
  have := e.rule
  unfold Rule at this
  unfold rank
  omega

private theorem key_before {r s j : ℕ} (hi : p.d ≤ j) (rj : r ≤ j) (sj : s ≤ j)
    (e : Next K p q) (atj : (p.key r j).Lt (q.key s j)) :
    Before (p.key r) (q.key s) := by
  refine ⟨j,atj,?_⟩
  intro i ji
  simp [key,e.above i (Or.inl (by omega)),show r < i by omega,show s < i by omega,show r ≤ i by omega,show s ≤ i by omega]

theorem Next.logical (e : Next K p q) : Before p.home q.home := by
  by_cases hi : p.d = q.d
  · refine key_before (j:=p.d) le_rfl le_rfl (by omega) e ?_
    rw [hi]
    have r := e.rule
    unfold Rule at r
    change (p.key q.d q.d).Lt (q.key q.d q.d)
    simp only [key,Digit.Lt,slot,Nat.lt_irrefl,Nat.le_refl,ite_true,ite_false,rank]
    have x : p.addr q.d = p.a := by rw [← hi]; rfl
    rw [x,show q.addr q.d=q.a from rfl]
    split_ifs <;> omega
  by_cases lt : p.d < q.d
  · refine key_before (j:=q.d) (by omega) (by omega) le_rfl e ?_
    have r := e.rule
    unfold Rule at r
    simp only [key,Digit.Lt,slot,lt,Nat.le_of_lt lt,Nat.le_refl,ite_true,Nat.lt_irrefl,ite_false,
      e.above _ (Or.inl lt)]
    simp only [true_and,false_or]
    split_ifs <;> omega
  have gt : q.d < p.d := by omega
  refine key_before (j:=p.d) le_rfl le_rfl (by omega) e ?_
  have r := e.rule
  unfold Rule at r
  simp only [key,Digit.Lt,slot,gt,Nat.le_of_lt gt,Nat.le_refl,ite_true,Nat.lt_irrefl,ite_false,
    e.above _ (Or.inr gt)]
  simp only [true_and,false_or]
  split_ifs <;> omega

theorem Next.physical (e : Next K p q) (x : Legal K H p) :
    Before (p.key p.b) (q.key q.g) := by
  have r := e.rule
  unfold Rule at r
  have u := x.first
  have v := x.last
  by_cases eq : p.b = p.d
  · have t : q.g = q.d := by omega
    rw [eq,t]
    exact e.logical
  have hi : p.d < p.b := by omega
  have same : q.g = p.b := by omega
  rw [same]
  refine key_before (j:=p.b) (by omega) le_rfl le_rfl e ?_
  simp only [key,Digit.Lt,slot,Nat.lt_irrefl,Nat.le_refl,ite_true,ite_false,e.above _ (Or.inl hi),
    true_and,false_or,rank]
  split_ifs <;> omega

end Job
end Barrier.Timeline
