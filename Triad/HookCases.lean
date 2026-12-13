import Triad.Selector
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace Hooks
open scoped Fin.CommRing

/- Each column is indexed by t+1, including the two ordinary positions. -/
def near : Fin 10 → Bool × Int × Int
  | 0 => (true,-1,0)
  | 1 => (true,0,0)
  | 2 => (false,0,0)
  | 3 => (false,1,0)
  | 4 => (false,1,1)
  | 5 => (true,1,1)
  | 6 => (true,1,2)
  | 7 => (true,2,2)
  | 8 => (false,2,2)
  | 9 => (false,3,2)

def shadow (i : Fin 10) := ((near i).1, (near i).2.1 - (near i).2.2, (near i).2.2 % 4)

set_option maxHeartbeats 5000000 in
theorem table : ∀ i j, shadow i = shadow j → i = j := by decide +kernel

theorem local_unique {f g : Residue} {x y w : U} (a : Select f x) (ne : x ≠ y)
    (eq : ∀ i, i ≠ x → i ≠ y → f i = g i)
    (b : Select g w) (cand : w=x ∨ w=y)
    {t s : Fin 10} {u v : Fin 4}
    (of₁ : f y = bit u) (of₂ : g y = bit v)
    (q : ((u.val : Int) + (near t).2.2) % 4 = ((v.val : Int) + (near s).2.2) % 4)
    (o : (near t).1 = (near s).1)
    (d : (near t).2.1 - (near t).2.2 = (near s).2.1 - (near s).2.2) :
    w = x ∧ u = v ∧ t = s := by
  have h := recognize a ne eq
  have r : w=x := cand.resolve_right (by rintro rfl; exact h.1 b)
  subst w
  have uv := bit_laws.1 u v (of₁.symm.trans (((h.2.mp b).symm).trans of₂))
  subst v
  refine ⟨rfl,rfl,table _ _ (Prod.ext o (Prod.ext d ?_))⟩
  change (near t).2.2 % 4 = (near s).2.2 % 4
  omega

theorem translate (k : Nat) :
    k*(2*k+77) = 60*k + k*(2*k+15) + 2*k := by ring

theorem port_div (k : Nat) :
    Nat.gcd (2*k+15) (k*(2*k+77) - 60*k) ∣ 15 := by
  rw [translate, Nat.add_assoc, Nat.add_sub_cancel_left]
  let d := Nat.gcd (2*k+15) (k*(2*k+15) + 2*k)
  have h : d ∣ 2*k+15 := Nat.gcd_dvd_left _ _
  have g : d ∣ k*(2*k+15) + 2*k := Nat.gcd_dvd_right _ _
  have v : d ∣ 2*k := (Nat.dvd_add_right (dvd_mul_of_dvd_right h k)).mp g
  exact (Nat.dvd_add_right v).mp h

theorem at_most_fifteen (k : Nat) :
    Nat.gcd (2*k+15) (k*(2*k+77) - 60*k) ≤ 15 :=
  Nat.le_of_dvd (by decide) (port_div k)

end Hooks

