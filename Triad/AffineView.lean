import Triad.RawLift
import Mathlib.Algebra.Module.Defs

/-! Every active rotation updates the display, whether or not a
sweep actually uses the site. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

namespace Plot
variable {α U : Type} {s t g : ℕ} {P : Plot U g s t}
  {f h : Flags g} {r w : Patch U s t} {a b : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}
  {M : Mask g} {W V : Gaps α g} {tag : α → Tag s} {L : Labels α} {v y : Local α g}
  {X Y : Stack (Extra α s) U s t}
variable {Z : Type} [AddCommGroup Z] [Module Digit Z] (Δ : Box → U → Z)

def tone (P : Plot U g s t) (tag : α → Tag s) (a : Fin g) : List α → Digit
  | x::_ => Panel.tint (down (P.digit tag a x))
  | [] => 0

def credit (P : Plot U g s t) (tag : α → Tag s) (W : Gaps α g) (a : Fin g) : Z :=
  if m : ∃ r, P.pick (P.flags tag W) r a then
    P.tone tag a (W a) • Δ m.choose.1 m.choose.2.1
  else 0

def total (P : Plot U g s t) (tag : α → Tag s) (W : Gaps α g) :=
  ∑ a, P.credit Δ tag W a

theorem pick.credit (m : P.pick (P.flags tag W) r a) :
    P.credit Δ tag W a=P.tone tag a (W a) • Δ r.1 r.2.1 := by
  have p : ∃ r, P.pick (P.flags tag W) r a := ⟨r,m⟩
  rw [Plot.credit,dite_eq_left p,m.owned p.choose_spec]

theorem credit_eq (q : P.flags tag W=P.flags tag V) (e : W a=V a) :
    P.credit Δ tag W a=P.credit Δ tag V a := by
  unfold credit
  rw [q,e]

theorem gain (d : Act (P.rule tag L) v a y) (p : P.pick (P.flags tag v.W) r a) :
    P.credit Δ tag y.W a=P.credit Δ tag v.W a+Δ r.1 r.2.1 := by
  have q := p
  rw [(same_background d).flags] at q
  obtain ⟨m,e,w,_⟩ := d.rot
  have k := (p.fit e).2.2
  rw [p.credit,q.credit,w,e,tone,tone,digit_of p.raw,digit_of p.raw,k,down_up]
  have adj : Panel.tint (tag y.x r.2.2.1.level)=
      Panel.tint (down (tag y.x r.2.2.1.level))+1 :=
    by simpa only [up_down] using Panel.tint_up (down (tag y.x r.2.2.1.level))
  rw [adj,add_smul,one_smul]

theorem increase (d : Act (P.rule tag L) v a y) (p : P.pick (P.flags tag v.W) r a) :
    P.total Δ tag y.W=P.total Δ tag v.W+Δ r.1 r.2.1 := by
  obtain ⟨_,_,_,off⟩ := id d.rot
  have q : ∑ j∈univ.erase a, P.credit Δ tag y.W j =
      ∑ j∈univ.erase a, P.credit Δ tag v.W j := sum_congr rfl
    (fun j e => credit_eq Δ (same_background d).flags.symm (off j (mem_erase.mp e).1))
  unfold total
  rw [←sum_erase_add _ _ (mem_univ a),←sum_erase_add _ (P.credit Δ tag v.W) (mem_univ a),
    q,gain Δ d p,add_assoc]

end Plot
end
end Barrier.Lift

