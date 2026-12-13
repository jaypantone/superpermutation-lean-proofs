import Triad.Parents

/-! The unchosen branches in the 36-trit prediction are also safe to
read on the post-turn stationary order. We allow a prediction made with
any replacement barrier, whether a weak threshold could realize it or not. -/
namespace Barrier.Timeline
open Job

variable {K : Arity} {H n i j k l : ℕ} {f : ℕ → Job} {p q r : Job}

def Possible (K : Arity) (p r : Job) : Prop :=
  ∃ b, Next K {p with b := b} r

theorem Possible.same (act : Next K p q) (alt : Possible K p r)
    (eq : q.d = r.d) : q.a = r.a ∧ q.op = r.op := by
  obtain ⟨b,u⟩ := alt
  have v := act.rule
  have w := u.rule
  have a := act.parent_branch
  have c : r.d=p.d+1 → p.addr (p.d+1) = r.a := u.parent_branch
  have fix : Job.a {p with b:=b} = p.a := rfl
  simp only [Job.Rule,fix] at v w
  omega

theorem Possible.higher (act : Next K p q) (alt : Possible K p r)
    (lt : q.d < r.d) :
    r.d = q.d+1 ∧ r.a=q.addr (q.d+1) ∧ r.op=2 ∧ r.r ≤ q.a := by
  obtain ⟨b,u⟩ := alt
  have v := act.rule
  have w := u.rule
  have a := act.above (q.d+1) (Or.inr (Nat.lt_succ_self _))
  have c : r.d=p.d+1 → p.addr (p.d+1) = r.a := u.parent_branch
  have fix : Job.a {p with b:=b} = p.a := rfl
  simp only [Job.Rule,fix] at v w
  have level : r.d=q.d+1 := by omega
  refine ⟨level,?_,by omega,by omega⟩
  rw [← a]
  rcases show q.d+1=p.d ∨ q.d=p.d by omega with e|e
  · rw [e]
    change r.a=p.a
    omega
  rw [e]
  exact (c (by omega)).symm

theorem Window.unused (w : Window K H n f i j) (seedrange : i ≤ k+2)
    (kl : k+1 < l) (lj : l ≤ j) (alt : Possible K (f k) r) (h1 h2 : ℕ) :
    r.box h1 ≠ (f l).box h2 := by
  intro bad
  have d : r.d=(f l).d := congrArg Box.level bad
  have c : r.a=(f l).a := congrArg Box.child bad
  have o : r.op=(f l).op := congrArg Box.kind bad
  have := w.hi
  have act := w.walk.next k (by omega)
  have ne : (f (k+1)).d ≠ r.d := by
    intro eq
    obtain ⟨a,u⟩ := alt.same act eq
    exact w.different_role (by omega) kl lj (eq.trans d) (a.trans c) (u.trans o)
  have start : i ≤ k+1 := by
    by_contra u
    rcases w.initial with zero|seed
    · omega
    have a := seed.first
    rw [show i-2=k by omega] at a
    obtain ⟨b,u⟩ := alt
    have e := act.rule
    have z := u.rule
    simp only [Rule] at e z
    omega
  have sub := w.part start (Nat.le_of_lt kl) lj
  have := sub.mono.1
  obtain ⟨level,child,op,num⟩ := alt.higher act (by omega)
  have r_eq : r.r = (f l).r := by
    have projected := congrArg Box.terminal bad
    simp only [Job.box,op,← o,ite_true] at projected
    exact projected
  have e := (sub.climb.upper (d.symm.trans level)).2 (child.symm.trans c)
  have := e.2 (o.symm.trans op)
  omega

end Barrier.Timeline
