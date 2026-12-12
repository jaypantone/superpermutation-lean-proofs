import Sweep.Schedule
import Sweep.End
import Wave.Window

namespace Sweep
open Wave
variable [Plan]

theorem precision_bound {n : ℕ} (ev : Even depth)
    (level : 2^(start depth)≤n) (hi : n<2^(start (depth+2))) :
    ∃ w : List (Fin n), SuperpermutationBounds.Covers w ∧
      (w.length:ℝ)≤Round4.Rate.baseline n+(2+4175/(1000*(accuracy units:ℝ)))*(n-4).factorial := by
  let r := 2^units+1
  have hs := height
  have large : floorRoles ≤ r := Wave.room
  have period : Radius.period∣r := by
    have h : Odd (depth+1) := by obtain ⟨a,e⟩ := ev; exact ⟨a,by omega⟩
    have z : Radius.period=side+1 := by unfold Radius.period; rw [side_eq]
    dsimp only [r]; rw [z,units,pow_mul 2 depth (depth+1)]
    simpa only [one_pow] using h.nat_add_dvd_pow_add_pow side 1
  have odd : Odd r := by
    refine ⟨2^(units-1),?_⟩
    dsimp only [r]; rw [← pow_succ' (2:ℕ) (units-1),Nat.sub_add_cancel (by omega)]
  obtain ⟨A,p⟩ := Parameters.choose large (show 2^units+1=r by rfl) rfl
  have res : r%3=2 := by
    obtain ⟨i,e⟩ := ev
    have eq : units=2*(i*(depth+1)) := by unfold units; rw [e]; ring
    unfold r
    rw [eq,pow_mul 2 2]
    have md : Nat.ModEq 3 ((2^2)^(i*(depth+1))) (1^(i*(depth+1))) :=
      (show Nat.ModEq 3 (2^2) 1 by decide).pow _
    simpa [Nat.ModEq] using md.add_right 1
  have size : Growth r n := Wave.set_up level hi
  obtain ⟨m,S,room,half,old,price,circles,pending⟩ := schedule p hs odd period res size
  obtain ⟨big,fit⟩ := accuracy_bounds hs
  exact complete_word S big (fit.trans p.narrow) size room half old price circles pending

end Sweep
