import Triad.TrackSupply

namespace Barrier.Lift
noncomputable section
open Gap Finset
open scoped Classical

def labels (A : ℕ) : Labels (Fin A) where
  size := A
  label i := i.val+1
  positive _ := by omega
  bound _ := by omega
  unique x y h := by
    change (x.val:ℤ)+1=y.val+1 at h
    omega

def silent (A g : ℕ) : Rule (Fin A) (Fin g) where
  lab := labels A
  digit _ _ := 0
  order := order g
  all := order_all
  once := order_once g
  test _ _ := false
  select _ _ := false
  qualified _ _ h := by contradiction
  real _ _ h := by contradiction

def idle (A g : ℕ) : Pilot (Fin A) g := ⟨fun _ _ => False,1,fun _ _ => 0⟩

theorem idle_ok (A g k : ℕ) : (idle A g).Valid (silent A g) k := by
  have n (M u a b) : ¬ (idle A g).across M u a b := by
    rintro ⟨⟨_,m,_⟩,_⟩
    exact m
  constructor
  all_goals intros
  all_goals first | contradiction | solve | exact (n _ _ _ _ (by assumption)).elim

theorem deal_exists (A g k : ℕ) : Nonempty (Deal (Fin A) g k) := by
  let d := (idle A g).restrict (silent A g) (ticket 0 (0,0,(fun _ => 0),(fun _ => 0)))
  exact ⟨⟨Unit,Unit,Lottery.pure (),Lottery.pure (),fun _ _ => d,
    fun _ _ => (idle_ok A g k).ok _,fun _ _ _ => rfl⟩⟩
end
end Barrier.Lift

