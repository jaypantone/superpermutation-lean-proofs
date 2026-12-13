import Triad.Rig
import Mathlib.Data.Fintype.Pi

/-! Only a finite set of job positions and physical boxes is needed.
Unused coordinates of the path are zero and all live branch numbers
and return indices stay in the ranges used for allocation. -/
namespace Barrier.Timeline
noncomputable section
open Job Finset
open scoped Classical

structure Tree (K : Arity) (H : ℕ) : Prop where
  positive : 1 ≤ H
  zero : K 0=0
  live : ∀ i, 1≤ i → i≤H → 0<K i

structure Proper (K : Arity) (H : ℕ) (p : Job) : Prop where
  legal : Legal K H p
  normal : p.normal H
  allowed : ∀ i, p.d≤ i → i≤H → p.addr i<K i
  returned : p.r≤K (p.d-1)
  plain : p.op<2 → p.r=0

variable {K : Arity} {p r : Job} {H n m i j : ℕ} {f : ℕ → Job}

theorem Proper.step (a : Proper K H p) (e : Next K p r) (l : Legal K H r)
    (norm : r.normal H) (mem : r.op≠2 → r.r=if r.op=3 then p.r else 0) :
    Proper K H r := by
  have d := e.rule
  unfold Rule at d
  have small : r.op<2 → r.r=0 := by
    intro h
    rw [mem (by omega),ite_eq_right (by omega : ¬r.op=3)]
  refine ⟨l,norm,?_,?_,small⟩
  · intro k lo hi
    by_cases same : r.d=k
    · subst k
      exact l.child
    have := e.levels
    rw [← e.above _ (Or.inr (by omega))]
    exact a.allowed _ (by omega) hi
  have q := l.kind
  rcases lt_trichotomy r.op 2 with b|b|b
  · rw [small b]; omega
  · rcases d with d|d|d|d|d|d
    · omega
    · omega
    · omega
    · omega
    · omega
    rw [show r.d-1=p.d by omega]
    have := a.legal.child
    omega
  rw [mem (by omega),ite_eq_left (show r.op=3 by omega),show r.d=p.d by omega]
  exact a.returned

theorem Script.proper (a : Script K H n f) (l : i<n) : Proper K H (f i) := by
  induction i with
  | zero =>
    refine ⟨a.legal _ l,a.normal _ l,?_,by rw [a.zero]; omega,fun _ => a.zero⟩
    intro j h u
    have := a.root.1
    rw [show j=(f 0).d by omega]
    exact (a.legal _ l).child
  | succ i ih =>
    exact (ih (by omega)).step (a.next _ l) (a.legal _ l) (a.normal _ l) (a.memory _ l)

abbrev Addresses (K : Arity) (H : ℕ) := (i : Fin (H+1)) → Fin (K i.val + 1)
abbrev Spots (K : Arity) (H : ℕ) := Fin (H+1) × Fin 4 × Addresses K H

theorem Proper.short (a : Proper K H p) (i : ℕ) : p.addr i < K i+1 := by
  by_cases l : p.d≤ i ∧ i≤H
  · exact Nat.lt_succ_of_lt (a.allowed i l.1 l.2)
  rw [a.normal i (by omega)]
  omega

def Proper.spot (a : Proper K H p) : Spots K H :=
  (⟨p.d,by have := a.legal.first; have := a.legal.last; have := a.legal.high; omega⟩,
   ⟨p.op,by have := a.legal.kind; omega⟩,
   fun i => ⟨p.addr i.val,a.short i.val⟩)

theorem Proper.same {a : Proper K H p} {b : Proper K H r} (e : a.spot=b.spot) :
    p.home=r.home := by
  have d : p.d=r.d := congrArg (fun x => x.1.val) e
  have op : p.op=r.op := congrArg (fun x => x.2.1.val) e
  have ad : p.addr=r.addr := by
    funext i
    by_cases h : i≤H
    · exact congrArg (fun x => (x.2.2 ⟨i,by omega⟩).val) e
    rw [a.normal _ (by omega),b.normal _ (by omega)]
  funext i
  simp only [Job.home,Job.key,Job.slot,Job.rank,d,op,ad]

def capacity (K : Arity) (H : ℕ) := Fintype.card (Spots K H)

theorem Script.bound (a : Script K H n f) : n≤capacity K H := by
  let S : Fin n → Spots K H := fun i => (a.proper i.isLt).spot
  have h (i j : Fin n) (l : i < j) : S i≠S j := by
    intro eq
    have e := a.logical l j.isLt
    rw [Proper.same eq] at e
    exact Before.irrefl e
  have inj : Function.Injective S := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (h _ _ l e).elim
    · exact l
    exact (h _ _ l e.symm).elim
  simpa [capacity] using Fintype.card_le_of_injective S inj

end
end Barrier.Timeline

