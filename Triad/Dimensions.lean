import Triad.StockSet

/-! Sizing hypotheses. Field zero is reserved for extra digits.
Only the upper envelope b is required to be monotone. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset

structure Sized (K : Arity) (c : Config) (d b : Width) : Prop where
  tree : Tree K c.H
  root : c.K=K c.H
  count : c.k=2048
  children : ∀ i, 1≤ i → i≤c.H → K i+1=3^d i
  chunk : c.A=3^d c.H
  mono : Monotone b
  cover : ∀ i, 1≤ i → i≤c.H → d i≤b i
  lower : ∀ j, j≤c.H → j+41≤b j
  overlay : ∀ j, j≤c.H → 10*(3*b j+1)≤start d (max 1 (j-1))

variable {K : Arity} {c : Config} {d b : Width} {X Y : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem Sized.arity (a : Sized K c d b) (l : 1≤ i) (u : i≤c.H) : K i<3^d i :=
  Nat.lt_of_succ_le (a.children i l u).le

theorem Sized.below (a : Sized K c d b) (l : i≤j) (u : j≤c.H) : K i<3^b j := by
  by_cases t : i=0
  · rw [t,a.tree.zero];exact Nat.pow_pos (by decide)
  exact (a.arity (by omega) (l.trans u)).trans_le (Nat.pow_le_pow_right (by decide)
    ((a.cover _ (by omega) (l.trans u)).trans (a.mono l)))

theorem range_place (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    X.place.kind<kinds ∧ X.place.level≤c.H ∧ X.place.count≤K X.place.level := by
  rcases x.place with ⟨p,e,r,_⟩|⟨j,l,r,_⟩
  · rw [r]
    have l := (e.legal.first.trans e.legal.last).trans e.legal.high
    have u := e.legal.child
    change p.fromKind<kinds ∧ p.fromLevel≤c.H ∧ p.fromCount≤K p.fromLevel
    unfold fromKind fromLevel fromCount kinds
    have := e.returned
    split_ifs <;> omega
  rw [r]
  rw [a.count] at l
  unfold length at l
  simp only [Badge.pos,kind,kinds,a.root]
  split_ifs <;> omega

theorem stages_mem (a : Sized K c d b) (x : Badge.Good (stock K c) X) :
    X.face.phase∈stages c.H := by
  obtain ⟨l,t,_⟩ := range_place a x
  rw [stages,mem_product,mem_range,mem_range]
  exact ⟨l,Nat.lt_succ_of_le t⟩

theorem limb (x : Badge.Good (stock K c) X) (k : ℕ) (t : X.place.level<k) :
    (k≤c.H → X.place.path k<K k) ∧ (c.H<k → X.place.path k=0) := by
  rcases x.place with ⟨p,e,r,_⟩|⟨j,_,r,_⟩
  · rw [r] at t ⊢
    change p.fromLevel<k at t
    have z : p.d≤k := by unfold fromLevel at t;split at t <;> omega
    simp only [source,Job.path,ite_eq_left t]
    exact ⟨e.allowed _ z,fun u => e.normal _ (.inr u)⟩
  rw [r] at t ⊢
  change c.H<k at t
  exact ⟨fun u => (t.not_ge u).elim,fun _ => rfl⟩

end
end Barrier.Lift.Wiring

