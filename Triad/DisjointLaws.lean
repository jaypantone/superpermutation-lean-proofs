import Triad.Exchange

/-! Factor expectations on disjoint supports. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

def Uses (S : Finset ι) (f : (ι → α) → β) :=
  ∀ x y, (∀ i∈S, x i=y i) → f x=f y

variable {f : (ι → α) → β} {u v : (ι → α) → ℝ}

theorem Uses.map (h : Uses S f) (g : β → γ) : Uses S (fun x => g (f x)) :=
  fun x y e => congrArg g (h x y e)

theorem Uses.enlarge (h : Uses S f) (t : S⊆T) : Uses T f :=
  fun x y e => h x y (fun i k => e i (t k))

theorem Uses.pair {g : (ι → α) → γ} (h : Uses S f) (k : Uses T g) :
    Uses (S ∪ T) (fun x => (f x,g x)) :=
  fun _ _ e => Prod.ext (h _ _ (fun _ q => e _ (mem_union_left _ q)))
    (k _ _ (fun _ q => e _ (mem_union_right _ q)))

theorem Uses.update (h : Uses S f) (e : i∉S) (x : ι → α) (y : α) :
    f (Function.update x i y)=f x :=
  h _ _ fun _ q => Function.update_of_ne (by rintro rfl; contradiction) _ _

theorem Uses.reduce (h : Uses (insert i S) u) (p : Lottery α) :
    Uses S (fun x => p.avg (fun y => u (Function.update x i y))) := by
  intro x y e
  refine p.congr fun t => h _ _ ?_
  intro j m
  by_cases q : j=i
  · rw [q,Function.update_self,Function.update_self]
  rw [Function.update_of_ne q,Function.update_of_ne q]
  exact e _ ((mem_insert.mp m).resolve_left q)

namespace IID
variable (a : IID p μ)
include a

theorem coordinate (i : ι) (g : α → ℝ) : μ.avg (fun x => g (x i))=p.avg g := by
  rw [←a.resample i]
  simp only [Function.update_self,μ.const]

theorem pair (s : Uses S u) (t : Uses T v) (e : Disjoint S T) :
    μ.avg (fun x => u x*v x)=μ.avg u*μ.avg v := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    obtain ⟨x,_⟩ := μ.choice (fun _ => 0)
    have h : u=(fun _ => u x) := funext (fun y => s _ _ (by simp))
    conv_lhs => rw [h]
    rw [μ.mul]
    exact congrArg (· * μ.avg v) ((μ.const (u x)).symm.trans (congrArg μ.avg h.symm))
  | @insert i S h ih =>
    have m := disjoint_insert_left.mp e
    rw [←a.resample i (fun x => u x*v x),←a.resample i u]
    simpa only [t.update m.1,p.mul_right] using ih (s.reduce p) m.2

theorem events {P Q : (ι → α) → Prop} (x : Uses S P) (y : Uses T Q) (l : Disjoint S T) :
    μ.prob (fun z => P z ∧ Q z)=μ.prob P*μ.prob Q := by
  simp only [Lottery.prob,flag_and]
  exact a.pair (x.map flag) (y.map flag) l

theorem product {s : Finset β} {r : β → Finset ι} {F : β → (ι → α) → ℝ}
    (h : ∀ i∈s, Uses (r i) (F i)) (e : (↑s : Set β).PairwiseDisjoint r) :
    μ.avg (fun x => ∏ i∈s, F i x)=∏ i∈s, μ.avg (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.const]
  | @insert i s q ih =>
    have d : Disjoint (r i) (s.biUnion r) := by
      rw [disjoint_left]
      intro j b t
      obtain ⟨k,u,z⟩ := mem_biUnion.mp t
      exact disjoint_left.mp (e (mem_insert_self _ _) (mem_insert_of_mem u)
        (by rintro rfl; contradiction)) b z
    have m : Uses (s.biUnion r) (fun x => ∏ j∈s, F j x) := by
      intro x y t
      exact prod_congr rfl (fun j u => h _ (mem_insert_of_mem u) _ _
        (fun k z => t _ (mem_biUnion.mpr ⟨_,u,z⟩)))
    simp only [prod_insert q]
    rw [a.pair (h _ (mem_insert_self _ _)) m d,ih (fun j u => h _ (mem_insert_of_mem u))
      (fun _ j _ k => e (mem_insert_of_mem j) (mem_insert_of_mem k))]

end IID
end
end Barrier.Sampling

