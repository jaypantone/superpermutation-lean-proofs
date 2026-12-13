import Triad.Trajectory

/-! Actual posts at old jobs still permit the inverse probe long after
that job. The argument includes attempted lower sites and both seeds. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
universe u v w

namespace Device
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {x y : W} {p r : Job} {c d : C} {s : Sheet}
  {n i j k h q : ℕ} {f : ℕ → Job} {time : ℕ} {v : ℕ → Virtual W Entry}

theorem Laws.effect (L : D.Laws K H) (e : D.edge p c h x y) :
    Edit (D.sheet p y).grade (D.sheet p x).grade h ∧
    MassEdit (D.sheet p y).mass (D.sheet p x).mass h := by
  have ne (t : ℕ) (th : t ≠ h) : p.box t ≠ p.box h := fun a => th (congrArg Box.height a)
  obtain ⟨a,b,m⟩ := L.update _ _ _ _ _ e
  exact ⟨⟨fun t th => (L.away _ _ _ _ _ e _ (ne t th)).1,a,b⟩,
    ⟨fun t th => (L.away _ _ _ _ _ e _ (ne t th)).2,m⟩⟩

theorem Laws.extend_probe (L : D.Laws K H) (e : D.edge p c h x y)
    (free : ∀ t, r.box t ≠ p.box h)
    (low : ∀ t, r.g ≤ t → t < r.b → t < h)
    (a : (D.probe r x).Actual d s k H) :
    (D.probe r y).Actual d s k H := by
  have eq := L.fixed e free
  obtain ⟨arr,m,post,fail,ok,u⟩ := a
  change Arrival (D.sheet r x).grade s.grade r.g k H at arr
  change MassEdit (D.sheet r x).mass s.mass k at m
  change r.b = barrier (D.sheet r x).grade r.g H at post
  have kb := arr.bounds.1
  rw [← post] at kb
  rw [eq] at arr m post
  refine ⟨arr,m,post,?_,?_,?_⟩
  · intro t g b
    have eqt := L.lower _ _ _ _ _ e r d t (low t g (Nat.lt_of_lt_of_le b kb))
    simpa only [probe,eqt] using fail t g b
  · intro b
    simpa only [probe,L.lower _ _ _ _ _ e r d k (low k arr.start b)] using ok b
  intro b
  simpa only [probe,L.lower _ _ _ _ _ e r d k (low k arr.start b)] using u b

namespace Trace
variable {u : ℕ → C} (T : D.Trace H f time v K n u)
include T

theorem immediate (qn : q < n) :
    ∃ k, (D.probe (f q) (v (q+1)).raw).Actual
      (u q) (D.rawSheet f v q) k H := by
  obtain ⟨k,a⟩ := T.selected qn
  have g := T.law.good T.walk qn
  have z := (T.step q qn).2.1
  obtain ⟨edit,charge⟩ := T.law.effect a.chosen
  have flag : (f q).b = barrier (D.sheet (f q) (v (q+1)).raw).grade (f q).g H :=
    (Layout.Cut.barriers z g (by omega)).symm
  refine ⟨k,⟨edit,a.lo,a.hi,?_,T.after_top qn⟩,charge,flag,?_,?_,?_⟩
  · intro j lo hi
    by_contra e
    exact a.skip _ lo hi (T.law.ready _ (T.walk.legal q qn) _ _ _ lo
      (Nat.le_trans (Nat.le_of_lt hi) a.hi) (Nat.one_le_iff_ne_zero.mpr e)).1
  · intro j lo hi fail
    exact fail (T.law.rejects _ _ _ _ (a.reverse g lo hi))
  · intro _
    simp only [probe,T.law.accepts _ _ _ _ _ a.chosen,ne_eq,not_false_eq_true,reduceCtorEq]
  intro _
  simp only [probe,T.law.accepts _ _ _ _ _ a.chosen,Option.getD_some]
  rfl

theorem probing (win : Window K H n f i q) (ij : i ≤ j+2)
    (jk : j < k) (kq : k ≤ q) :
    ∃ h, (D.probe (f j) (v k).raw).Actual
      (u j) (D.rawSheet f v j) h H := by
  have := win.hi
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j=k
    · subst k
      exact T.immediate (by omega)
    obtain ⟨h,a⟩ := ih (by omega) (by omega)
    obtain ⟨t,lo,_,e⟩ := T.change (q:=k) (by omega)
    refine ⟨h,T.law.extend_probe e (fun u => win.fresh ij (by omega : j<k) (by omega) u t)
      ?_ a⟩
    intro u g b
    by_cases ki : i ≤ k
    · have sub : Window K H n f i k := ⟨win.part le_rfl ki (by omega),win.initial⟩
      exact Nat.lt_of_lt_of_le (sub.low ij (by omega) u g b) lo
    rcases win.initial with zero|seed
    · omega
    have := seed.two
    rw [show j=i-2 by omega] at g b
    have := seed.homeD
    omega

end Trace
end Device
end
end Barrier


