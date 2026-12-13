import Triad.ClosedFamily
import Triad.ExtensionRate

/-! Iterated transport with an ordered list of fresh ordinary letters.
We insert from the right end of the list. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Transport

variable {α : Type} {a xs ys : List α} {s y : α} {rs us : Rows α} {r : Row α}

def grow : List α → Rows α → Rows α
  | [],rs => rs
  | y::ys,rs => packingRows (grow ys rs) y

def tax (rs : Rows α) := (rs.map Row.charge).sum

theorem tax_append (rs us : Rows α) : tax (rs++us)=tax rs+tax us := by simp [tax]

theorem grow_sum (xs : List α) (rs us : Rows α) :
    grow xs (rs++us)=grow xs rs++grow xs us := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [grow,ih,packingRows,List.flatMap_append]

theorem grow_cat (xs ys : List α) (rs : Rows α) :
    grow (xs++ys) rs=grow xs (grow ys rs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,grow,ih]

theorem grow_nil (xs : List α) : grow xs ([] : Rows α)=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [grow,ih,packingRows]

theorem base_add (p : BasedOn a s rs) (q : BasedOn a s us) : BasedOn a s (rs++us) :=
  fun r m => (List.mem_append.mp m).elim (p r) (q r)

structure Fresh (a : List α) (s : α) (xs : List α) : Prop where
  enough : 3≤a.length
  plain : (xs++a).Nodup
  apart : s∉xs++a

namespace Fresh

theorem size (p : Fresh a s xs) : 3≤(xs++a).length := by
  rw [List.length_append]
  have := p.enough
  omega

theorem rest (p : Fresh a s (y::ys)) : Fresh a s ys :=
  ⟨p.enough,(List.nodup_cons.mp p.plain).2,fun h => p.apart (List.mem_cons_of_mem _ h)⟩

theorem new (p : Fresh a s (y::ys)) : y∉ys++a := (List.nodup_cons.mp p.plain).1
theorem diff (p : Fresh a s (y::ys)) : y≠s :=
  fun q => p.apart (List.mem_cons.mpr (Or.inl q.symm))

theorem after' (p : Fresh a s (xs++ys)) : Fresh (ys++a) s xs := by
  have := p.enough
  refine ⟨by rw [List.length_append];omega,?_,?_⟩
  · rw [← List.append_assoc]
    exact p.plain
  rw [← List.append_assoc]
  exact p.apart

theorem before' (p : Fresh a s (xs++ys)) : Fresh a s ys := by
  have k := p.after'
  exact ⟨p.enough,k.plain.of_append_right,fun h => k.apart (List.mem_append_right _ h)⟩

theorem base (p : Fresh a s xs) (b : BasedOn a s rs) :
    BasedOn (xs++a) s (grow xs rs) := by
  induction xs with
  | nil => exact b
  | cons x xs ih => exact (ih p.rest).transport p.new p.diff

theorem ready (p : Fresh a s (y::ys)) (b : BasedOn a s rs) :
    ∀ r∈grow ys rs, Ready y r ∧ r.base.length=(ys++a).length :=
  (p.rest.base b).ready p.new p.diff

theorem complete [DecidableEq α] (p : Fresh a s xs) (b : BasedOn a s rs)
    (c : BlockComplete a rs) : BlockComplete (xs++a) (grow xs rs) := by
  induction xs with
  | nil => exact c
  | cons x xs ih =>
    exact (ih p.rest).transport (p.rest.base b) p.rest.plain
      (List.length_pos_iff.mp (by have := p.rest.size;omega)) p.new

theorem mult (p : Fresh a s xs) (b : BasedOn a s rs) :
    (grow xs rs).length=Ext.ext a.length xs.length*rs.length ∧
    tax (grow xs rs)=Ext.ext a.length xs.length*tax rs := by
  induction xs with
  | nil => simp [grow,Ext.ext]
  | cons x xs ih =>
    obtain ⟨g,h⟩ := ih p.rest
    unfold tax at *
    rw [grow,packingRows_length _ _ _ (p.ready b),packingRows_charge_sum _ _ _ (p.ready b),
      List.length_append,List.length_cons,Ext.ext,g,h]
    constructor <;> ring

end Fresh
end Barrier.Assemble

