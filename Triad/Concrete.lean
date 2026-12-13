import Triad.LocalUndo
import Triad.Separated

/-! Discharging the local laws of the replay theorem on the pair and
prefix implementation. In particular this needs only the allocation
of full masked sections to their bands and the choice of a section for
each request. No theorem about the inverse is an input to cover. -/
namespace Barrier.Kit
noncomputable section
open Triad Timeline Timeline.Job Marker
variable {α U D : Type*} {s t : ℕ} (P : Kit α U D s t) (K : Arity) (H : ℕ)

theorem acts {p : Job} {c : D} {h : ℕ} {x y : P.State} (e : P.edge p c h x y) :
    (P.device K H).Rotation p h x y := by
  obtain ⟨_,_,d⟩ := selected e
  exact d.rotation K H

theorem laws : (P.device K H).Laws K H where
  possible _ _ _ := guide_possible
  forward _ _ _ _ _ _ := single_out
  reverse _ _ _ _ _ _ := single_in
  earlier p c h x y e k _ l := by
    obtain ⟨_,_,d⟩ := selected e
    rw [forward_iff,backward_iff]
    exact d.low_domain p c l
  ready p _ c h x _ _ := P.positive K H x p c h
  away _ _ _ _ _ e := (P.acts K H e).away
  update _ _ _ _ _ e := (P.acts K H e).update
  rejects _ _ _ _ no := misses (mt backward_iff.mpr no)
  accepts _ _ _ _ _ := actual_trial
  lower _ _ _ _ _ e := (P.acts K H e).lower
  light _ _ _ _ _ e := (P.acts K H e).light

variable {P K H} {f : ℕ → Job} {n h k g : ℕ} {p : Job} {c : D} {x y : P.State}
  {u : U} {i : Site s t}

/-- Online tree inversion for actual tagged pairs with shared candidate
boxes and the actual masked ternary matching, for arbitrary schedule size. -/
theorem cover (P : Kit α U D s t) (a : Script K H n f) (time : ℕ)
    (v : Virtual P.State Entry) (cut : ((P.device K H).layout H f).Cut n v.raw)
    (cap : ∀ z : Box, Device.Required f H n z → 9 ≤ P.grade v.raw z) :
    ∃! w, (P.device K H).Origin H f time n w v :=
  (P.laws K H).cover a.toWalk a.root time v cut cap

theorem unique (P : Kit α U D s t) (a : Script K H n f) (time : ℕ)
    {v w z : Virtual P.State Entry}
    (l : (P.device K H).Origin H f time n v z)
    (r : (P.device K H).Origin H f time n w z) : v=w :=
  (P.laws K H).unique a.toWalk a.root l r

theorem Spin.cross (a : Spin P p h u i x y) (eq : P.choose p c h = u) (g : ℕ) :
    Transfer (P.bank p x c) (P.bank p y c) g h (coord i) := by
  refine ⟨?_,?_,?_⟩
  · intro r _ rh
    exact emits_iff.symm.trans ((a.low_domain p c rh).trans takes_iff)
  · simp only [bank,readBoard,boxBoard,eq,a.turn,Stack.board_turn]
    exact Board.jump_of_spin (x.property _ _) a.ready
  intro l le
  simp only [bank,readBoard,boxBoard,eq,a.turn,Stack.board_turn]
  exact common_mask (x.property _ _) a.ready le

theorem Spin.prefix (a : Spin P p h u i x y) :
    key (P.tag x.val.mobile) i.1.level=i.1 ∧ key (P.tag y.val.mobile) i.1.level=i.1 := by
  refine ⟨(Board.preconditions (x.property _ _) a.ready).1,?_⟩
  rw [a.turn]
  exact (x.property (p.box h) u i).1

theorem departure {q : ℕ}
    (a : ((P.device K H).layout H f).At q c h x y) :
    ∃ i, Departs (P.bank (f q) x c) (f q).g h (coord i) ∧
      Spin P (f q) h (P.choose (f q) c h) i x y := by
  obtain ⟨i,w,d⟩ := selected a.chosen
  refine ⟨i,⟨a.lo,w.2,?_⟩,d⟩
  intro r lo hi h
  exact a.skip _ lo hi ((forward_iff (K:=K) (H:=H)).mpr (emits_iff.mpr h))

theorem arrival {q : ℕ}
    (a : ((P.device K H).layout H f).At q c h x y) :
    ∃ i, Arrives (P.bank (f q) y c) (f q).g h (coord i) ∧
      Spin P (f q) h (P.choose (f q) c h) i x y := by
  obtain ⟨i,m,w⟩ := departure a
  exact ⟨i,inverse_at (w.cross rfl _) m,w⟩

end
end Barrier.Kit

