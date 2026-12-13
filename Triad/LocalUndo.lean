import Triad.LowTest

/-! The inverse trial only needs a single subtraction from one site's
post color to reconstruct the old grade. No unavailable tail of the
old mobile tag is supplied. -/
namespace Barrier.Kit
noncomputable section
open Triad Timeline Timeline.Job Marker
open scoped Classical
variable {α U D : Type*} {s t : ℕ} {P : Kit α U D s t} {x y : P.State} {p r : Job}
  {h k : ℕ} {u : U} {i : Site s t} {c : D} {H : ℕ} {K : Arity}

theorem selected (a : P.edge p c h x y) : ∃ i, P.out p c h x i ∧
    Spin P p h (P.choose p c h) i x y := by
  obtain ⟨i,o,d⟩ := a
  have on := emit.live o
  exact ⟨i,o,(P.tray _).full _ _ on i.2,(P.band _ _ _ on).1,d⟩

theorem succeeds (e : P.back p c h y i) : P.trial p c h y =
    some ((P.tray (p.box h)).grade (repaint (y.val.paint P.tag (p.box h)) (P.choose p c h) i)) := by
  have hit : ∃ a, P.back p c h y a := ⟨i,e⟩
  unfold trial
  rw [dite_eq_left hit,takeIn.unique (Classical.choose_spec hit) e]

theorem misses (e : ¬∃ a, P.back p c h y a) : P.trial p c h y = none := by
  unfold trial
  rw [dite_eq_right e]

namespace Spin
variable (e : Spin P p h u i x y)
include e

theorem colors : y.val.paint P.tag (p.box h) (u,i) = up (x.val.paint P.tag (p.box h) (u,i)) := by
  change (y.val.board (p.box h) u).digit P.tag i = _
  rw [e.turn,Stack.board_turn]
  exact (Board.preconditions (x.property _ _) e.ready).2.2.2

theorem unchanged (a : Pin U s t) (ne : a ≠ (u,i)) :
    x.val.paint P.tag (p.box h) a = y.val.paint P.tag (p.box h) a := by
  rw [e.turn]
  exact x.val.off_paint _ _ _ _ ne

theorem old :
    repaint (y.val.paint P.tag (p.box h)) u i = x.val.paint P.tag (p.box h) := by
  unfold repaint
  rw [e.colors,down_up]
  funext a
  by_cases z : a=(u,i)
  · subst a
    rw [Function.update_self]
  rw [Function.update_of_ne z,e.unchanged a z]

theorem lower (r : Job) (d : D) (l : k<h) : P.trial r d k x = P.trial r d k y := by
  have eq := e.before r d l
  have v : x.val.paint P.tag (r.box k)=y.val.paint P.tag (r.box k) := x.val.paint_eq _ _ (e.low l)
  by_cases m : ∃ a, P.back r d k x a
  · obtain ⟨a,w⟩ := m
    have u : P.back r d k y a := eq.result w
    rw [succeeds w,succeeds u,v]
  have n : ¬∃ a, P.back r d k y a := by
    rintro ⟨a,w⟩
    exact m ⟨a,eq.symm.result w⟩
  rw [misses m,misses n]

theorem low_domain (r : Job) (d : D) (l : k<h) :
    (∃ a, P.out r d k x a) ↔ ∃ a, P.back r d k y a := by
  have eq := e.before r d l
  exact reverse_domain.trans (exists_congr (fun _ => eq.result_iff))

theorem rotation (K : Arity) (H : ℕ) : (P.device K H).Rotation p h x y := by
  refine ⟨?_,Panel.change e.active e.unchanged e.colors,fun r d _ => e.lower r d,?_⟩
  · intro z ne
    have same : x.val.pair z=y.val.pair z := by
      rw [e.turn,x.val.off_turn _ _ _ _ ne]
    have m := x.val.paint_eq P.tag z same
    simp only [device,grade,mass,m,and_self]
  intro r d
  funext l
  simp only [device,info,e.turn,Stack.turn,raised]
  split
  · next b =>
      have ne : l ≠ which p h := by
        intro eq
        have t : l.height = max (p.d+1) h := congrArg Lamp.height eq
        omega
      simp only [ite_eq_right ne]
  · rfl

end Spin

theorem actual_trial (e : P.edge p c h x y) :
    P.trial p c h y=some (P.grade x (p.box h)) := by
  obtain ⟨i,u,s⟩ := selected e
  have b : P.back p c h y i := by
    unfold back boxBoard
    rw [s.turn,Stack.board_turn]
    exact (emit.spin (x.property _ _) u).2
  rw [succeeds b,s.old]
  rfl

end
end Barrier.Kit

