import Triad.Stock

/-! Each candidate slot gets its own set of raw gaps. Using only
the first qualifying site of each such set simplifies independence. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

abbrev Patch (U : Type) (s t : ℕ) := Box × Pin U s t
abbrev Flags (g : ℕ) := Fin g → Bool

structure Plot (U : Type) (g s t : ℕ) where
  raw : Patch U s t → Finset (Fin g)
  disjoint : ∀ r w a, a∈raw r → a∈raw w → r=w
  allowed : Box → U → Prop
  limit : ℕ → ℕ
  mono : Monotone limit
  band : ∀ z u i a, a∈raw (z,u,i) →
    limit (z.height-1)≤ i.1.level.val ∧ i.1.level.val<limit z.height
  width : 0<t

namespace Plot
variable {α U : Type} {s t g : ℕ} (P : Plot U g s t)
  {f h : Flags g} {r w : Patch U s t} {a b : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}

def has (r : Patch U s t) (f : Flags g) := (P.raw r).filter (fun j => f j=true)
def pick (f : Flags g) (r : Patch U s t) (a : Fin g) :=
  a∈P.has r f ∧ ∀ b∈P.has r f, a≤b
def select (f : Flags g) (a : Fin g) : Bool := decide (∃ r, P.pick f r a)

variable {P}
theorem pick.raw (p : P.pick f r a) : a∈P.raw r := (mem_filter.mp p.1).1
theorem pick.passes (p : P.pick f r a) : f a=true := (mem_filter.mp p.1).2
theorem pick.owned (p : P.pick f r a) (q : P.pick h w a) : r=w :=
  P.disjoint _ _ _ p.raw q.raw
theorem pick.unique (p : P.pick f r a) (q : P.pick f r b) : a=b :=
  le_antisymm (p.2 _ q.1) (q.2 _ p.1)
theorem pick.sel (p : P.pick f r a) : P.select f a=true := decide_eq_true ⟨_,p⟩
theorem selected (p : P.select f a=true) : ∃ r, P.pick f r a := of_decide_eq_true p
theorem pick.exists' (p : a∈P.raw r) (q : f a=true) : ∃ b, P.pick f r b := by
  have h : (P.has r f).Nonempty := ⟨_,mem_filter.mpr ⟨p,q⟩⟩
  exact ⟨_,min'_mem _ h,fun _ u => min'_le _ _ u⟩
theorem pick.iff_of (e : ∀ j∈P.raw r, f j=h j) : P.pick f r a ↔ P.pick h r a := by
  have t : P.has r f=P.has r h := filter_congr (fun _ v => by rw [e _ v])
  unfold pick
  rw [t]

variable (P)
def stocked (f : Flags g) (z : Box) : Set (Pin U s t) := {p | ∃ a, P.pick f (z,p) a}
theorem finite (f : Flags g) (z : Box) : (P.stocked f z).Finite := by
  let R (a : Fin g) (p : Pin U s t) := P.pick f (z,p) a
  have q : (P.stocked f z) ⊆ ⋃ a, {p | R a p} := by
    rintro p ⟨a,r⟩
    exact Set.mem_iUnion.mpr ⟨a,r⟩
  refine Set.Finite.subset (Set.finite_iUnion (fun a => ?_)) q
  have h : Set.Subsingleton {p | R a p} := fun _ x _ y => (Prod.mk.inj (pick.owned x y)).2
  exact Set.Subsingleton.finite h

def enabled (f : Flags g) (M : Mask g) (z : Box) (u : U) (l : Block s) :=
  ∀ k : Fin t, ∃ a, P.pick f (z,u,l,k) a ∧ M a=0

def panel (f : Flags g) (M : Mask g) (z : Box) : Panel U s t where
  allowed := P.allowed z
  sites := (P.finite f z).toFinset
  enabled := P.enabled f M z
  full u l e k := Set.Finite.mem_toFinset _ |>.mpr (by
    obtain ⟨a,p,_⟩ := e k
    exact ⟨a,p⟩)

variable {P} {M : Mask g}
theorem listed : (u,i)∈(P.panel f M z).sites ↔ ∃ a, P.pick f (z,u,i) a :=
  Set.Finite.mem_toFinset _

theorem in_band (e : (P.panel f M z).enabled u l) :
    P.limit (z.height-1)≤l.level.val ∧ l.level.val<P.limit z.height := by
  obtain ⟨a,p,_⟩ := e ⟨0,P.width⟩
  exact P.band _ _ (l,_) a p.raw

end Plot
end
end Barrier.Lift

