import Triad.Guesser

/-! At a putative common row we compare the actual predecessor with a
second source whose rotation goes to that same row. That second rotation
can be in a different section, even in an unused block. Its actual next
state and actual next barrier are separate variables. -/
namespace Barrier.Device
noncomputable section
open Timeline Timeline.Job Ledger
universe u v w

structure Challenge {W : Type u} {C : Type v} {A : Type w} (D : Device W C A)
    (H : ℕ) (K : Arity) (time n m q h t : ℕ) (f g : ℕ → Job)
    (v z : ℕ → Virtual W Entry) (a b : ℕ → C) (d : Demand) : Prop where
  left : D.Trace H f time v K n a
  right : D.Trace H g time z K m b
  qn : q < n
  qm : q < m
  guided : D.guess = guide K H
  sync : D.Sync f g q
  actual : (D.layout H f).At q (a q) h (v q).raw (v (q+1)).raw
  other : D.Rotation (f q) t (z q).raw (v (q+1)).raw
  live : (f q).d ≤ t
  high : t ≤ H
  paid : Apply (time+q) (D.spool H g time z q) (D.spool H f time v (q+1)) d

namespace Challenge
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n m q h t time : ℕ} {f g : ℕ → Job}
  {v z : ℕ → Virtual W Entry} {a b : ℕ → C} {d : Demand}
  (X : D.Challenge H K time n m q h t f g v z a b d)
include X

theorem files : (v q).R = (z q).R := by
  rw [← (X.left.physical X.qn.le).2,← (X.right.physical X.qm.le).2]
  exact (add_demand D H f time v q).same_view X.paid

theorem prior : D.credit H f v q 1 = D.credit H g z q 1 := by
  by_cases eq : q=0
  · subst q; rfl
  refine (X.left.physical X.qn.le).1.common (X.right.physical X.qm.le).1
    (add_demand D H f time v q) X.paid ?_
  simp only [pages,atLag,ite_eq_left (show 1 ≤ q by omega),ne_eq,not_false_eq_true,reduceCtorEq]

theorem recent {p : ℕ} (e : q=p+1) :
    D.sent H f v p = D.sent H g z p := by
  have u := X.prior
  rw [e] at u
  simpa [credit] using u

theorem prior_sheet {p : ℕ} (e : q=p+1) :
    D.sheet (f p) (v q).raw = D.sheet (g p) (z q).raw := by
  have := X.qn
  have free (i k : ℕ) : (f p).box i ≠ (f q).box k := by
    rw [e]
    exact (show Possible K (f p) (f (p+1)) from
      ⟨(f p).b,X.left.walk.next p (by omega)⟩).disjoint i k
  rw [← X.sync.past p (by omega)]
  exact ((X.left.law.rotation X.actual.chosen).fixed (fun i => free i h)).trans
    (X.other.fixed (fun i => free i t)).symm

theorem tests_equal {p : ℕ} (e : q=p+1) :
    tests (D.rawSheet f v q).grade (D.rawSheet f v q).mass (f q).g H =
      tests (D.sheet (f q) (z q).raw).grade (D.sheet (f q) (z q).raw).mass (f q).g H := by
  have := X.qn
  have := X.qm
  obtain ⟨k,l⟩ := X.left.selected (q:=p) (by omega)
  obtain ⟨j,r⟩ := X.right.selected (q:=p) (by omega)
  obtain ⟨u,_,s⟩ := X.left.incoming (by omega) l
  obtain ⟨w,_,_⟩ := X.right.incoming (by omega) r
  have prev := X.sync.past p (by omega)
  have post := X.prior_sheet e
  rw [e] at post
  have same := X.recent e
  unfold sent message at same
  rw [← show (f p).g=(g p).g by rw [prev]] at w same
  rw [← post] at w
  have align := read_previous (L:=D.lookup H (f p) (v p).raw)
    (M:=D.lookup H (g p) (z p).raw) (R:=0) u w (congrArg ((0:Message) + ·) same)
  rw [s] at align
  have f1 := X.left.true_answer X.guided (q:=p) (by omega)
  have f2 := X.right.true_answer X.guided (q:=p) (by omega)
  rw [← show (f p).b=(g p).b by rw [prev]] at f2
  rw [← e] at f1 f2
  rw [f1,f2] at align
  rw [align,X.sync.start,X.sync.sheet]
  rfl

end Challenge
end
end Barrier.Device

