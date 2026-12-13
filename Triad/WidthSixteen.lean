import Triad.CheckpointCount
import Triad.Conditional

/-! The hook families are available on every circular order. Neither
their existence nor the numerical supply is an assumption here. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} [DecidableEq α] {a xs d : List α} {s : α} {b : ℕ}

theorem above_all (h : Fresh a s xs) (size : xs.length=16) (e : a.length=4*b)
    (g : d.Perm a) : Above a xs s (2*b) (Lap.rows b) d := by
  have t : ∃ S : List (Lap.Checkpoint a.length Lap.anchor),
      S.Nodup ∧ S.length=2*4^14*(Lap.sites b).card := by
    rw [e]
    exact Lap.full_inventory b
  obtain ⟨S,v,l⟩ := t
  unfold Lap.rows
  rw [← l]
  exact Lap.produce h size (by omega) (by omega) S v g

omit [DecidableEq α] in
theorem based_single (a : List α) (s : α) (u : 3≤a.length)
    (p : a.Nodup) (g : s∉a) : BasedOn a s [⟨a,s,a.length⟩] := by
  intro r m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨⟨p,g,by dsimp;omega,le_rfl⟩,List.Perm.refl _,rfl,Or.inl rfl⟩

theorem width16 (h : Fresh a s xs) (size : xs.length=16) (e : a.length=4*b) :
    ∃ A Z, Ext.ext a.length 16=A+Z ∧ a.length*Z≤1828*Ext.ext a.length 16 ∧
    ∀ d, d.Perm a → Above a xs s (2*b) A d := by
  have y := based_single a s h.enough h.plain.of_append_right
    (fun m => h.apart (List.mem_append_right _ m))
  obtain ⟨v,u,z⟩ := choose_one h y (above_all h size e (List.Perm.refl _))
  have l := z.left
  rw [(h.mult y).1,z.count,List.length_singleton,Nat.mul_one,Nat.one_mul,size] at l
  exact ⟨_,_,l,by rw [e] at l ⊢; exact Lap.rate l,fun _ => above_all h size e⟩

open Cost
variable {n c d₁ : ℕ} {a₁ xs₁ ys : Word n} {s₁ y z : Fin n}
  {rs ds : Rows (Fin n)} {t : Totals}

theorem via_seed (nval : n=(ys++(xs₁++a₁)).length+3)
    (r : Records t a₁.length c d₁) (h : Seed a₁ s₁ rs ds t)
    (floor : Fresh a₁ s₁ ((y::ys)++xs₁)) (last : Last (ys++(xs₁++a₁)) y s₁ z)
    (slots : xs₁.length=16) (tail : ys.length≤3) (even : a₁.length%4=0) :
    HasSuperpermutationOfLengthAtMost n (envelope n (error c d₁)) := by
  obtain ⟨b,e⟩ := Nat.dvd_of_mod_eq_zero even
  obtain ⟨A,Z,q,l,all'⟩ := width16 floor.before' slots e
  apply via_contours (w:=⟨Ext.ext a₁.length 16,A,Z⟩) (q:=2*b) nval r h
    ⟨floor,last,slots,tail,by omega,by rw [slots],q,
     l.trans (Nat.mul_le_mul_right _ (by decide : 1828≤2220))⟩
  exact fun u m => all' _ (h.valid _ m).2.1

end Barrier.Assemble

