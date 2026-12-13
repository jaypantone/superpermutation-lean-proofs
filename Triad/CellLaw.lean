import Triad.Rates

/-! Generate a gap up to a finite cutoff. Overflow gets a marker with
three resident tags. It cannot impersonate a test success. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}

abbrev Cell (s : ℕ) := List (Option (Tag s))
abbrev Field (g s : ℕ) := Fin g → Cell s
def tags (v : Cell s) : List (Tag s) := v.filterMap id
def others (v : Cell s) : ℕ := v.count none

@[simp] theorem tags_none (v : Cell s) : tags (none::v)=tags v := by simp [tags]
@[simp] theorem tags_some (u : Tag s) (v : Cell s) : tags (some u::v)=u::tags v := by simp [tags]
@[simp] theorem tags_nil : tags ([] : Cell s)=[] := rfl
@[simp] theorem others_none (v : Cell s) : others (none::v)=others v+1 := by simp [others]
@[simp] theorem others_some (u : Tag s) (v : Cell s) : others (some u::v)=others v := by simp [others]
@[simp] theorem others_nil : others ([] : Cell s)=0 := rfl

def spill (s : ℕ) : Cell s := [some 0, some 0, some 0]

namespace Rates
variable (r : Rates)

def cell (s : ℕ) : ℕ → Lottery (Cell s)
  | 0 => Lottery.pure (spill s)
  | k+1 => r.mix (Lottery.pure [])
    ((Lottery.all (Tag s)).bind fun u => (cell s k).map (List.cons (some u)))
    ((cell s k).map (List.cons none))

theorem cell_finite (s k : ℕ) : Finite (r.cell s k) := by
  induction k with
  | zero => exact Finite.pure _
  | succ k ih =>
    rw [cell]
    exact r.finite (Finite.pure _) (Finite.bind (Finite.all _) fun _ => Finite.map ih _) (Finite.map ih _)

theorem step (k : ℕ) (P : Cell s → Prop) :
    (r.cell s (k+1)).prob P=r.x*flag (P [])+
    r.y*(Lottery.all (Tag s)).avg (fun u => (r.cell s k).prob (fun v => P (some u::v)))+
    r.z*(r.cell s k).prob (fun v => P (none::v)) := rfl

theorem empty (k : ℕ) : (r.cell s (k+1)).prob (fun v => v=[])=r.x := by
  rw [r.step]
  simp [Lottery.prob,flag,Lottery.const]

theorem join_some (k : ℕ) (t : Tag s) (w : Cell s) :
    (r.cell s (k+1)).prob (fun v => v=some t::w)=
    r.y/3^s*(r.cell s k).prob (fun v => v=w) := by
  rw [r.step]
  simp only [List.cons.injEq,Option.some.injEq,
    Lottery.prob,flag_and, Lottery.mul, Lottery.mul_right]
  have h := uniform_atom t
  simp only [Lottery.prob,Tag,Color,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [h]
  simp [flag]
  ring

theorem join_none (k : ℕ) (w : Cell s) :
    (r.cell s (k+1)).prob (fun v => v=none::w)=
    r.z*(r.cell s k).prob (fun v => v=w) := by
  rw [r.step]
  simp [Lottery.prob,flag,Lottery.const]
  left
  refine (r.cell s k).congr fun x => ?_
  by_cases e : x=w <;> simp [e]

theorem cell_atom (k : ℕ) (w : Cell s) (e : w.length < k) :
    (r.cell s k).prob (fun v => v=w)=
      r.x*(r.y/3^s)^(tags w).length*r.z^(others w) := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    cases w with
    | nil => simp [r.empty]
    | cons a w =>
      simp only [List.length_cons,Nat.add_lt_add_iff_right] at e
      cases a with
      | none => rw [r.join_none,ih _ e,others_none,tags_none,pow_succ];ring
      | some u => rw [r.join_some,ih _ e,others_some,tags_some,List.length_cons,pow_succ];ring

end Rates
end
end Barrier.Sampling

