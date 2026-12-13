import Triad.Kit

/-! The inverse test at an enabled low depth is a prefix computation.
Deeper mobile digits and the deeper prefix blocks may differ arbitrarily. -/
namespace Barrier
noncomputable section
open Triad Timeline Timeline.Job Marker

variable {α : Type*} {s t : ℕ} {tag : α → Tag s}
  {A : Block s → Prop} {B C : Board α s t}

structure BeforeTest (tag : α → Tag s) (A : Block s → Prop) (B C : Board α s t) : Prop where
  pairs : B.pair=C.pair
  agree : ∀ a, A a → ∀ j, j ≤ a.level → tag B.mobile j=tag C.mobile j

namespace BeforeTest
variable (e : BeforeTest tag A B C)
include e

theorem symm : BeforeTest tag A C B :=
  ⟨e.pairs.symm,fun a u j v => (e.agree a u j v).symm⟩

theorem prefix_at {a : Block s} (on : A a) {j : Fin s} (le : j ≤ a.level) :
    key (tag B.mobile) j = key (tag C.mobile) j :=
  key_eq _ (fun _ l => e.agree _ on _ (le_trans l.le le))

theorem path {a : Block s} (on : A a) {j : Fin s} (le : j ≤ a.level) :
    B.path tag j=C.path tag j := by
  funext k
  simp only [Board.path,Board.digit,Board.front,e.prefix_at on le,e.pairs]

theorem result {a : Site s t} (r : takeIn tag A B a) : takeIn tag A C a := by
  have on := r.live
  have keyC := (e.prefix_at on le_rfl).symm.trans r.1
  refine ⟨keyC,?_,?_,?_⟩
  · intro j l m f
    change j<a.1.level at l
    have eq := e.prefix_at on l.le
    have mask : boardMask tag A B j := by
      unfold boardMask
      rw [eq]
      exact m
    refine r.2.1 j l mask ?_
    simpa only [readBoard,active,invPath,invTag,e.path on l.le,e.agree _ on j l.le] using f
  · change A (key (tag C.mobile) a.1.level)
    rwa [keyC]
  have v := r.2.2.2
  simpa only [readBoard,coord,invPath,invTag,e.path on le_rfl,
    e.agree _ on a.1.level le_rfl] using v

theorem result_iff {a : Site s t} : takeIn tag A B a ↔ takeIn tag A C a :=
  ⟨e.result,e.symm.result⟩

end BeforeTest

namespace Kit
variable {U D : Type*} {P : Kit α U D s t} {x y : P.State} {p r : Job}
  {h k : ℕ} {u : U} {i : Site s t}

structure Spin (P : Kit α U D s t) (p : Job) (h : ℕ) (u : U) (i : Site s t)
    (x y : P.State) : Prop where
  active : (u,i) ∈ (P.tray (p.box h)).sites
  band : P.limit (h-1) ≤ i.1.level.val
  turn : y.val=x.val.turn (p.box h) u (which p h) i

namespace Spin
variable (e : Spin P p h u i x y)
include e

theorem ready : ((x.val.board (p.box h) u).spin i).Ready P.tag := by
  have h := y.property (p.box h) u
  rw [e.turn,Stack.board_turn] at h
  exact h

theorem low {z : Box} (lt : z.height<h) :
    x.val.pair z = y.val.pair z := by
  have ne : z≠p.box h := fun a => lt.ne (congrArg Box.height a)
  rw [e.turn,x.val.off_turn _ _ _ _ ne]

theorem before (r : Job) (d : D) (lt : k<h) :
    BeforeTest P.tag (P.allow r d k) (P.boxBoard r d k x) (P.boxBoard r d k y) := by
  refine ⟨congrFun (e.low (z:=r.box k) lt) _,?_⟩
  intro a on j le
  have low : a.level.val < P.limit k := (P.band _ _ _ on).2
  have high := e.band
  have sub := P.mono (show k ≤ h-1 by omega)
  have ji : j < i.1.level := by omega
  have step := Board.jump_of_spin (x.property _ _) e.ready
  have eq := (step.past j ji).2
  change P.tag x.val.mobile j = P.tag y.val.mobile j
  rw [e.turn]
  exact eq

end Spin
end Kit
end
end Barrier

