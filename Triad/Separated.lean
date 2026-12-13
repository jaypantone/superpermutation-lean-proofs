import Triad.Rows

/-! Reduction from the two putative row visits to the chronological
matching theorem. Both strict and weak inequalities on slots are derived
here from the physical order, rather than assumed of the walks. -/
namespace Barrier.Circle
noncomputable section
open Timeline Timeline.Job Ledger Triad

structure AtSection {r w : ℕ} (X Y : Bank r w) (k t h : ℕ) (j i l : Slot r w)
    (x s y : ℕ) : Prop where
  transfer : ∃ g, Transfer X Y g t i
  placed : ∃ P : Placement r w, s = P.gap (X t).mobile i ∧
    (k=t → x=P.gap (X t).mobile j) ∧ (h=t → y=P.gap (Y t).mobile l)

variable {r w : ℕ} {X Y : Bank r w} {k t h x s y : ℕ} {j i l : Slot r w}

theorem placed_order (z : AtSection X Y k t h j i l x s y)
    (lo : t<k → s<x) (hi : h<t → y<s) : Ordered k t h j i l x s y := by
  obtain ⟨P,u,v,d⟩ := z.placed
  obtain ⟨g,m⟩ := z.transfer
  have pre : ∀ a, a < i.1 → (Y t).mobile a=(X t).mobile a :=
    fun a h => (m.edge.past a h).2.symm
  refine ⟨lo,hi,?_,?_,?_⟩
  · intro e p
    rw [u,v e]
    rcases p with e|⟨e,f⟩
    · exact P.depths _ _ _ _ e
    exact P.order _ _ _ _ e (fun _ _ => rfl) f
  · intro e p
    rw [u,d e]
    rcases p with e|⟨e,f⟩
    · exact P.depths _ _ _ _ e
    exact P.order _ _ _ _ e (fun a h => pre a (e ▸ h)) f
  intro e p
  subst l
  rw [u,d e]
  exact P.prefix_eq _ _ _ _ rfl pre rfl

end
end Barrier.Circle

namespace Barrier.Device.Challenge
noncomputable section
open Timeline Timeline.Job Ledger Circle Triad
universe u v w
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n m q h t time : ℕ} {f g : ℕ → Job}
  {v z : ℕ → Virtual W Entry} {a b : ℕ → C} {d : Demand}
  (X : D.Challenge H K time n m q h t f g v z a b d)
include X

theorem separate {s r k : ℕ} {i j l : Slot s r} {P : Arena} {ax x site y by' : ℕ}
    (rows : Rows P f n q k t h ax x site y by')
    (left right : C → Bank s r)
    (out : Departs (left (b q)) (f q).g k j)
    (back : Arrives (right (a q)) (f q).g h l)
    (spin : d.page = (demand D H g time z q).page →
      deposit (time+q+62) d.page.retire d.amount =
      deposit (time+q+62) (demand D H g time z q).page.retire (demand D H g time z q).amount →
      Transfer (left (b q)) (right (b q)) (f q).g t i ∧
        ∃ S : Placement s r, site = S.gap (left (b q) t).mobile i ∧
          (k=t → x=S.gap (left (b q) t).mobile j) ∧ (h=t → y=S.gap (right (b q) t).mobile l)) :
    False := by
  obtain ⟨lo,hi⟩ := X.detect.1
  have dl := (X.left.walk.legal _ X.qn).first
  have pos := rows.meeting X.left.walk X.qn lo hi back.lo
    (X.actual.le_bound (X.left.law.good X.left.walk X.qn) (X.left.step _ X.qn).2.1)
  have high := rows.earlier_height (Nat.le_trans dl back.lo)
  have ht : t≤h := le_of_not_gt fun e => pos.ordered.2.asymm (high e)
  have e := X.command ht
  obtain ⟨p,u,_⟩ := X.demand_eq ht
  obtain ⟨tr,placed⟩ := spin p u
  have cfg : AtSection (left (b q)) (right (b q)) k t h j i l x site y :=
    ⟨⟨_,tr⟩,placed⟩
  obtain ⟨v,w⟩ := (placed_order cfg (rows.later_height X.live) high).forced pos
  rw [e] at back
  exact no_cross tr out back v w

end
end Barrier.Device.Challenge

