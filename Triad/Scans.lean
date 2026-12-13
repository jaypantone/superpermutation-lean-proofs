import Triad.CellLaw

/-! A scan can either ignore outsiders, or require their absence. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}

abbrev Pattern (s : ℕ) := List (Tag s → Prop)
def scan (d : Bool) (P : Pattern s) (v : Cell s) :=
  List.Forall₂ (fun p u => p u) P (tags v) ∧ (d=true → others v=0)

theorem scan_some (d : Bool) (P : Pattern s) (p : Tag s → Prop) (u : Tag s) (v : Cell s) :
    scan d (p::P) (some u::v) ↔ p u ∧ scan d P v := by
  simp only [scan,tags_some,List.forall₂_cons,others_some,and_assoc]

theorem scan_none (d : Bool) (P : Pattern s) (v : Cell s) :
    scan d P (none::v) ↔ d=false ∧ scan d P v := by
  cases d <;> simp [scan]

theorem scan_empty (d : Bool) (P : Pattern s) : scan d P [] ↔ P=[] := by
  simp [scan,List.forall₂_nil_right_iff]

theorem scan_nil (d : Bool) (u : Tag s) (v : Cell s) : ¬ scan d [] (some u::v) := by
  simp [scan,List.forall₂_nil_left_iff]

theorem prob_false (q : Lottery α) : q.prob (fun _ => False)=0 := by
  simp [Lottery.prob,flag,Lottery.const]

theorem prob_and (q : Lottery α) (a : Prop) (E : α → Prop) :
    q.prob (fun x => a ∧ E x)=flag a*q.prob E := by simp only [Lottery.prob,flag_and,Lottery.mul]

namespace Rates
variable (r : Rates)
def cost : Pattern s → ℝ
  | [] => r.x
  | p::P => r.y*(Lottery.all (Tag s)).prob p*cost P

theorem cost_pos (P : Pattern s) : 0≤r.cost P := by
  induction P with
  | nil => exact r.stop.le
  | cons p P ih => exact mul_nonneg (mul_nonneg r.inside (Lottery.prob_pos _ _)) ih

theorem scan_nil_step (s k : ℕ) (d : Bool) :
    (r.cell s (k+1)).prob (scan d [])=
    r.x+r.z*(flag (d=false)*(r.cell s k).prob (scan d [])) := by
  rw [r.step]
  simp only [scan_empty,scan_nil,scan_none,prob_and,prob_false,Lottery.const,
    mul_zero,add_zero]
  simp [flag]

theorem scan_cons_step (k : ℕ) (d : Bool) (p : Tag s → Prop) (P : Pattern s) :
    (r.cell s (k+1)).prob (scan d (p::P))=
    r.y*(Lottery.all (Tag s)).prob p*(r.cell s k).prob (scan d P)+
    r.z*(flag (d=false)*(r.cell s k).prob (scan d (p::P))) := by
  rw [r.step]
  simp only [scan_empty,scan_some,scan_none,prob_and,Lottery.mul_right]
  have a : flag (p::P=[])=0 := by simp [flag]
  rw [a,mul_zero,zero_add,mul_assoc r.y ((Lottery.all _).prob _)]
  rfl

theorem bare (k : ℕ) (P : Pattern s) (e : P.length < k) :
    (r.cell s k).prob (scan true P)=r.cost P := by
  induction k generalizing P with
  | zero => omega
  | succ k ih =>
    cases P with
    | nil => simp [r.scan_nil_step,cost,flag]
    | cons p P =>
      rw [r.scan_cons_step,ih P (by simpa using e)]
      simp [cost,flag]


theorem loose (k : ℕ) (P : Pattern s) (e : P.length ≤ 2) :
    (r.cell s k).prob (scan false P)*(1-r.z)^(P.length+1)≤r.cost P := by
  have z := r.outside
  have l := sub_nonneg.mpr r.less.le
  induction k generalizing P with
  | zero =>
    have q : ¬scan false P (spill s) := by
      intro h
      have t : P.length=3 := h.1.length_eq
      omega
    change flag (scan false P (spill s))*_≤_
    rw [flag,ite_eq_right q,zero_mul]
    exact r.cost_pos P
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left (ih P e) z
    cases P with
    | nil =>
      rw [r.scan_nil_step]
      simp only [List.length_nil,zero_add,pow_one,cost,
        show flag True=1 from by simp [flag],one_mul] at *
      linarith only [h]
    | cons p P =>
      have w := mul_le_mul_of_nonneg_left (ih P (by simp only [List.length_cons] at e; omega))
        (mul_nonneg r.inside ((Lottery.all _).prob_pos p))
      have t := mul_le_mul_of_nonneg_right w l
      rw [r.scan_cons_step]
      simp only [List.length_cons,cost,show flag True=1 from by simp [flag],one_mul] at h ⊢
      rw [pow_succ _ (P.length+1)] at h ⊢
      linarith only [t,h]

end Rates
end
end Barrier.Sampling

