import Triad.Resolve
import Triad.Crossing

/-! Collision criterion with ledger, schedule, detector and local
prefix matching. The remaining geometric statements concern positions
in the circular order, the representation of sections by physical sites
and identification of the job preceding the putative common row. -/
namespace Barrier.Device.Challenge
noncomputable section
open Timeline Timeline.Job Ledger Triad
universe u v w
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n m q h t time : ℕ} {f g : ℕ → Job}
  {v z : ℕ → Virtual W Entry} {a b : ℕ → C} {d : Demand}
  (X : D.Challenge H K time n m q h t f g v z a b d)
include X

theorem impossible {s r k : ℕ} {i j l : Slot s r}
    (left right : C → Bank s r)
    (out : Departs (left (b q)) (f q).g k j)
    (back : Arrives (right (a q)) (f q).g h l)
    (inside : (f q).g ≤ t → t ≤ (f q).b → t ≤ h)
    (site : d.page = (demand D H g time z q).page →
      deposit (time+q+62) d.page.retire d.amount =
      deposit (time+q+62) (demand D H g time z q).page.retire (demand D H g time z q).amount →
      Transfer (left (b q)) (right (b q)) (f q).g t i)
    (positions : (f q).g ≤ t → t ≤ (f q).b → a q = b q →
      Transfer (left (b q)) (right (b q)) (f q).g t i →
      NoLater k j t i ∧ Later h l t i) : False := by
  obtain ⟨lo,hi⟩ := X.detect.1
  have th := inside lo hi
  have request := X.command th
  obtain ⟨copy,pay,_⟩ := X.demand_eq th
  have e := site copy pay
  obtain ⟨p,u⟩ := positions lo hi request e
  rw [request] at back
  exact no_cross e out back p u

end
end Barrier.Device.Challenge

