import Triad.Occupied

/-! The projections of slide inputs stay in the run interval, and
never occupy the position just after the two departing residents. -/
namespace Barrier.Lift
open Circle
variable {α : Type} {g : ℕ} {l z : Pair α} {I : α→Bool}
  {A : Plan α g} {W : Gaps α g} {i j k : Fin g} {u v t s : List α}

theorem monotone_filter (h : u++v=t++s) (e : u.length≤t.length) (I : α → Bool) :
    (u.filter I).length≤(t.filter I).length := by
  rcases List.append_eq_append_iff.mp h with ⟨_,q,_⟩|⟨r,q,_⟩
  · rw [q,List.filter_append,List.length_append];omega
  rw [q,List.length_append] at e
  rw [q,List.length_eq_zero_iff.mp (by omega : r.length=0),List.append_nil]

theorem Pair.Fits.from_first (h : l.Fits I (u++v)) (e : l.d≤u.length) :
    1≤(u.filter I).length := by
  have q : (l.p++[l.a])++(l.r++l.b::l.q)=u++v := by simp [h.eq,Pair.text,frame]
  simpa [h.p,h.a] using monotone_filter q (by simpa [d,first] using e) I

theorem Pair.Fits.to_second (h : l.Fits I (u++v)) (e : u.length < l.e) :
    (u.filter I).length ≤ 1 := by
  have q : u++v=(l.p++[l.a]++l.r)++(l.b::l.q) := by simp [h.eq,Pair.text,frame]
  simpa [h.p,h.r,h.a] using monotone_filter q (by
    simp only [Pair.e,second,List.length_append,List.length_singleton] at *
    omega) I

def Range (i j k : Fin g) (c : ℕ) :=
  Visits i.val j.val ⟨k.val,c⟩ ∧ (k.val=j.val → c≤1)

theorem order_test {i j k u v t c : ℕ}
    (ne : i≠j) (cross : i<j ↔ v<u) (x : j < i ↔ u<v)
    (a : span u v t)
    (b : u≤t → k ≤ i ∧ (k=i → 1≤c))
    (d : t<v → j≤k ∧ (k=j → c≤1)) :
    Visits i j ⟨k,c⟩ ∧ (k=j → c≤1) := by
  simp only [span] at a
  simp only [Visits,BeforeEq]
  split at a <;> split <;> omega

theorem gaps_cross {x y : ℕ} (m : AtGap A W i x) (n : AtGap A W j y) (s : i≠j) :
    i.val<j.val ↔ y<x := by
  refine ⟨m.lt n,fun t => ?_⟩
  exact lt_of_le_of_ne (n.le m t.le) (Fin.val_ne_of_ne s)

theorem span_range (p : l.Fits I (W i)) (q : z.Fits I (W j)) (h : i≠j)
    (s : W k=u++v)
    (w : span (offset A W i l.d) (offset A W j z.e) (offset A W k u.length)) :
    Range i j k (u.filter I).length := by
  have m := p.first_at A
  have n := q.second_at A
  have y := inside A W k (n:=u.length) (by rw [s,List.length_append];omega)
  refine order_test (Fin.val_ne_of_ne h) (gaps_cross m n h) (gaps_cross n m h.symm) w ?_ ?_
  · intro e
    refine ⟨(m.le y e),fun z => ?_⟩
    obtain rfl := Fin.ext z
    rw [s] at p
    exact p.from_first (by unfold offset at e;omega)
  intro e
  refine ⟨y.le n e.le,fun d => ?_⟩
  obtain rfl := Fin.ext d
  rw [s] at q
  exact q.to_second (by unfold offset at e;omega)

end Barrier.Lift

