import Triad.Rewind

/-! A prescribed sequence of jobs and barriers. Cell names are shared
between jobs. Only the previously consulted prefixes must be fresh.
The inverse is constructed by a genuine first-success search. -/
namespace Barrier
noncomputable section
open scoped Classical
universe u v w b

structure Layout (W : Type u) (C : Type w) (B : Type b) where
  H : ℕ
  start : ℕ → ℕ
  bound : ℕ → ℕ
  cell : ℕ → ℕ → B
  grade : W → B → ℕ
  edge : ℕ → C → ℕ → W → W → Prop

namespace Layout
variable {W : Type u} {C : Type w} {B : Type b}
variable (L : Layout W C B)

def grades (q : ℕ) (x : W) : Grades := fun j => L.grade x (L.cell q j)

def Cut (n : ℕ) (x : W) :=
  ∀ q, q < n →
    6 ≤ L.grades q x (L.bound q) ∧
    ∀ h, L.start q ≤ h → h < L.bound q → L.grades q x h < 6

def forward (q : ℕ) (c : C) (h : ℕ) (x : W) := ∃ y, L.edge q c h x y
def backward (q : ℕ) (c : C) (h : ℕ) (y : W) := ∃ x, L.edge q c h x y

structure At (q : ℕ) (c : C) (k : ℕ) (x y : W) : Prop where
  lo : L.start q ≤ k
  hi : k ≤ L.H
  chosen : L.edge q c k x y
  skip : ∀ h, L.start q ≤ h → h < k → ¬ L.forward q c h x

def Fire (q : ℕ) (c : C) (x y : W) : Prop := ∃ k, L.At q c k x y

structure Good (q : ℕ) : Prop where
  lo : L.start q ≤ L.bound q
  hi : L.bound q ≤ L.H
  fresh : ∀ p, p < q → ∀ i, L.start p ≤ i → i ≤ L.bound p →
    ∀ k, L.start q ≤ k → k ≤ L.H → L.cell p i ≠ L.cell q k
  next : ∀ c k x y z, L.edge q c k x y → L.edge q c k x z → y = z
  prev : ∀ c k x z y, L.edge q c k x y → L.edge q c k z y → x = z
  same : ∀ c k x y, L.edge q c k x y → ∀ j, L.start q ≤ j → j < k →
    (L.forward q c j x ↔ L.backward q c j y)
  ready : ∀ c k y, L.start q ≤ k → k ≤ L.H → 6 ≤ L.grades q y k → L.backward q c k y
  off : ∀ c k x y, L.edge q c k x y → ∀ z, z ≠ L.cell q k → L.grade x z = L.grade y z
  edit : ∀ c k x y, L.edge q c k x y → L.grades q y k ≤ L.grades q x k + 1

variable {L} {n q k h : ℕ} {x y z : W} {c : C}

theorem Cut.barriers (valid : L.Cut n x) (a : L.Good q) (lt : q < n) :
    barrier (L.grades q x) (L.start q) L.H = L.bound q := by
  obtain ⟨hit,miss⟩ := valid q lt
  exact le_antisymm (seek_le a.lo (Or.inl hit)) (hit_after a.lo a.hi miss)

theorem At.reverse (u : L.At q c k x y) (a : L.Good q)
    (lo : L.start q ≤ h) (lt : h < k) : ¬L.backward q c h y :=
  fun v => u.skip h lo lt ((a.same _ _ _ _ u.chosen _ lo lt).mpr v)

theorem At.le_bound (u : L.At q c k x y) (a : L.Good q) (valid : L.Cut (q+1) y) :
    k ≤ L.bound q := by
  by_contra! f
  exact u.reverse a a.lo f (a.ready _ _ _ a.lo a.hi (valid q (by omega)).1)

theorem At.preserve (u : L.At q c k x y) (a : L.Good q)
    (prev : ∀ p, p < q → L.Good p) (valid : L.Cut (q+1) y) :
    L.Cut q x := by
  intro p pq
  have e (i : ℕ) (lo : L.start p ≤ i) (hi : i ≤ L.bound p) :
      L.grades p x i = L.grades p y i :=
    a.off _ _ _ _ u.chosen _ (a.fresh p pq i lo hi k u.lo u.hi)
  obtain ⟨r,f⟩ := valid p (by omega)
  have lo : L.start p ≤ L.bound p := (prev p pq).lo
  refine ⟨by rwa [e _ lo le_rfl],?_⟩
  intro i gi ib
  rw [e _ gi ib.le]
  exact f i gi ib

theorem Good.single_output (a : L.Good q) (u : L.Fire q c x y) (v : L.Fire q c x z) :
    y = z := by
  obtain ⟨i,first⟩ := u
  obtain ⟨j,second⟩ := v
  rcases lt_trichotomy i j with e|e|e
  · exact (second.skip i first.lo e ⟨_,first.chosen⟩).elim
  · subst i
    exact a.next _ _ _ _ _ first.chosen second.chosen
  exact (first.skip j second.lo e ⟨_,second.chosen⟩).elim

theorem Good.single_input (a : L.Good q) (u : L.Fire q c x y) (v : L.Fire q c z y) :
    x = z := by
  obtain ⟨i,first⟩ := u
  obtain ⟨j,second⟩ := v
  rcases lt_trichotomy i j with e|e|e
  · exact (second.reverse a first.lo e ⟨_,first.chosen⟩).elim
  · subst i
    exact a.prev _ _ _ _ _ first.chosen second.chosen
  exact (first.reverse a second.lo e ⟨_,second.chosen⟩).elim

theorem Good.undo (a : L.Good q) (prev : ∀ p, p < q → L.Good p)
    (c : C) (valid : L.Cut (q+1) y) : ∃ x, L.Cut q x ∧ L.Fire q c x y := by
  let test := fun i => L.backward q c i y
  let i := seek (L.start q) (L.bound q) test
  have ok : test (L.bound q) := a.ready _ _ _ a.lo a.hi (valid _ (by omega)).1
  have lo : L.start q ≤ i := (seek_spec _ _ _).1
  have hi : i ≤ L.H := le_trans (seek_bound a.lo _) a.hi
  obtain ⟨x,e⟩ := seek_hit a.lo ok
  have u : L.At q c i x y := by
    refine ⟨lo,hi,e,?_⟩
    intro r gr ri f
    have tr : test r := (a.same _ _ _ _ e _ gr ri).mp f
    exact ri.not_ge (seek_le gr (Or.inl tr))
  exact ⟨x,u.preserve a prev valid,i,u⟩

end Layout
end
end Barrier
