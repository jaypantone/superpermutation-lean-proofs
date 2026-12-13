import Triad.DisjointLaws

/-! Joint events, atomic probabilities and exponential moments. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

variable {E : β → (ι → α) → Prop} {s : Finset β} {f : β → Finset ι}

theorem flags (s : Finset β) (t : β → Prop) : flag (∀ i∈s, t i)=∏ i∈s, flag (t i) := by
  induction s using Finset.induction_on with
  | empty => simp [flag]
  | insert i s q ih => simp only [forall_mem_insert,flag_and,ih,prod_insert q]

theorem count_pow (r : ℝ) (s : Finset β) (t : β → Prop) [DecidablePred t] :
    r^(s.filter t).card=∏ i∈s, (if t i then r else 1) := by
  rw [←prod_filter,prod_const]

theorem depend_one (i : ι) (g : α → β) : Uses {i} (fun x => g (x i)) :=
  fun _ _ t => congrArg g (t _ (mem_singleton_self _))

namespace IID
variable (a : IID p μ)
include a

theorem all (h : ∀ i∈s, Uses (f i) (E i)) (e : (↑s : Set β).PairwiseDisjoint f) :
    μ.prob (fun x => ∀ i∈s, E i x)=∏ i∈s, μ.prob (E i) := by
  simp only [Lottery.prob,flags]
  exact a.product (F:=fun i x => flag (E i x)) (fun _ u => (h _ u).map flag) e

theorem factors (S : Finset ι) (F : ι → α → ℝ) :
    μ.avg (fun x => ∏ j∈S, F j (x j))=∏ j∈S, p.avg (F j) := by
  rw [a.product (F:=fun j x => F j (x j)) (r:=fun j => {j}) (fun j _ => depend_one j (F j)) ?_]
  · exact prod_congr rfl fun j _ => a.coordinate j (F j)
  intro i _ j _ ne
  exact disjoint_singleton.mpr ne

theorem rectangle (S : Finset ι) (F : ι → α → Prop) :
    μ.prob (fun x => ∀ j∈S, F j (x j))=∏ j∈S, p.prob (F j) := by
  simp only [Lottery.prob,flags]
  exact a.factors S (fun j x => flag (F j x))

theorem atom [Fintype ι] (x : ι → α) :
    μ.prob (fun y => y=x)=∏ i, p.prob (fun t => t=x i) := by
  simpa only [mem_univ,forall_const,funext_iff] using
    a.rectangle univ (fun i y => y=x i)

theorem moment (r : ℝ) (h : ∀ i∈s, Uses (f i) (E i)) (e : (↑s : Set β).PairwiseDisjoint f) :
    μ.avg (fun x => r^(s.filter (fun i => E i x)).card)=
      ∏ i∈s, (1+(r-1)*μ.prob (E i)) := by
  let F (i : β) x := if E i x then r else 1
  simp only [count_pow]
  rw [a.product (F:=F) (r:=f) (fun i t => (h i t).map (fun y => if y then r else 1)) e]
  refine prod_congr rfl fun i _ => ?_
  have y : F i=(fun x => 1+(r-1)*flag (E i x)) := by
    funext x
    by_cases t : E i x <;> simp [F,t,flag]
  rw [y,μ.add,μ.mul,μ.const]
  rfl

end IID
end
end Barrier.Sampling

