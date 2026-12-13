import Triad.Challenge

/-! Consequences of the detector for two full forward histories. In
particular the hypothetical increment pays exactly the forecast due
in its own history, even though that forecast was made two jobs ago. -/
namespace Barrier.Device
noncomputable section
open Timeline Timeline.Job Ledger
universe u v w

namespace Challenge
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n m q h t time : ℕ} {f g : ℕ → Job}
  {v z : ℕ → Virtual W Entry} {a b : ℕ → C} {d : Demand}
  (X : D.Challenge H K time n m q h t f g v z a b d)
include X

theorem detect :
    ((f q).g ≤ t ∧ t ≤ (f q).b) ∧
    (t ≤ h → D.sent H f v q = D.sent H g z q) := by
  have rotated := X.left.law.rotation X.actual.chosen
  have lookup := (rotated.answers X.left.law).trans (X.other.answers X.left.law).symm
  have conclude (eq : ∀ r, Weak r → ∀ bit,
      forecast (D.sheet (f q) (v q).raw).grade (f q).g H r bit =
      forecast (D.sheet (f q) (z q).raw).grade (f q).g H r bit) :
      D.sent H f v q = D.sent H g z q := by
    unfold sent
    rw [← X.sync.message]
    unfold message
    rw [lookup]
    exact eq_prediction eq
  by_cases zero : q=0
  · have root : (f q).d=H := by rw [zero]; exact X.left.root.1
    have law := X.left.walk.legal q X.qn
    have := law.first
    have := law.last
    have := law.high
    have := X.live
    have := X.high
    refine ⟨⟨by omega,by omega⟩,fun _ => conclude ?_⟩
    intro r _ bit
    have e (u : Grades) : forecast u (f q).g H r bit = H :=
      le_antisymm (seek_bound (by omega) _)
        (Nat.le_trans (show H ≤ (f q).g by omega) (seek_spec _ _ _).1)
    rw [e,e]
  obtain ⟨arr,inc,bar⟩ := X.left.incoming X.qn X.actual
  obtain ⟨change,delta⟩ := X.other.effect
  have same := X.tests_equal (p:=q-1) (by omega)
  have det := detector arr change inc delta (by
    intro r rweak
    obtain ⟨i,rfl⟩ := weak_complete rweak
    exact congrFun same i)
  rw [bar] at det
  exact ⟨det.1,fun th => conclude (det.2 th)⟩

theorem post_file (le : t ≤ h) : (v (q+1)).R = (z (q+1)).R := by
  rw [X.left.record X.qn,X.right.record X.qm,X.files,X.detect.2 le,X.sync.same_key time le_rfl]

theorem same_Z (le : t ≤ h) : written f time v q = written g time z q := by
  unfold written
  rw [X.post_file le,X.sync.same_key time le_rfl]

theorem command (le : t ≤ h) : a q = b q := by
  rw [X.left.online_command X.qn,X.right.online_command X.qm,
    ← X.left.post X.qn,← X.right.authentic X.qm]
  unfold cmd
  have eq := X.right.law.unread time X.left.walk X.left.root X.qn X.other
    X.detect.1.1 (z (q+1)).R
  rw [X.post_file le,← eq.command]
  exact X.sync.same_query time X.left.walk X.left.root X.qn _ _

theorem demand_eq (le : t ≤ h) :
    d.page = (demand D H g time z q).page ∧
    deposit (time+q+62) d.page.retire d.amount =
      deposit (time+q+62) (demand D H g time z q).page.retire (demand D H g time z q).amount ∧
    D.spool H f time v (q+1) = D.spool H g time z (q+1) := by
  have p := (X.right.physical X.qm.le).1
  have next := (X.left.physical X.qn).1.receipt
  have fresh : d.page.fresh=some (note g time z q) := by
    have e := ((add_demand D H f time v q).slots.shared X.paid.slots).2.2.1
    rw [← e]
    change some (note f time v q) = _
    unfold note
    rw [X.same_Z le,X.sync.level]
  exact p.forced X.paid next fresh

end Challenge
end
end Barrier.Device

