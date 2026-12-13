import Triad.PairOdds

/-! The first qualifying draw from any finite group, in the
prescribed order. No division by the success probability. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

theorem union_exact (p : Lottery α) (S : Finset ι) (E : ι → α → Prop)
    (single : ∀ x i j, i∈S → j∈S → E i x → E j x → i=j) :
    p.prob (fun x => ∃ i∈S, E i x)=∑ i∈S, p.prob (E i) := by
  unfold Lottery.prob
  rw [←p.sum S (fun i x => flag (E i x))]
  refine p.congr fun x => ?_
  by_cases h : ∃ i∈S, E i x
  · rw [flag,ite_eq_left h]
    obtain ⟨i,m,u⟩ := h
    rw [sum_eq_single_of_mem i m]
    · simp [flag,u]
    intro j v t
    have k : ¬E j x := fun e => t (single x _ _ v m e u)
    simp [flag,k]
  rw [flag,ite_eq_right h]
  exact Eq.symm (sum_eq_zero fun i t => by
    have k : ¬E i x := fun e => h ⟨_,t,e⟩
    simp [flag,k])

variable [LinearOrder ι] {A B : α → Prop}

def skips (S : Finset ι) (A : α → Prop) (i : ι) (x : ι → α) :=
  ∀ j∈S, j < i → ¬A (x j)

def first (S : Finset ι) (A B : α → Prop) (x : ι → α) :=
  ∃ i∈S, B (x i) ∧ skips S A i x

theorem skipped (S : Finset ι) (A : α → Prop) (i : ι) :
    Uses (S.erase i) (skips S A i) := by
  intro x y t
  unfold skips
  apply propext
  have e : ∀ j∈S, j < i → x j=y j :=
    fun j m l => t _ (mem_erase.mpr ⟨l.ne,m⟩)
  exact ⟨fun h j m l => e _ m l ▸ h _ m l,fun h j m l => (e _ m l).symm ▸ h _ m l⟩

theorem first_depends (S : Finset ι) (A B : α → Prop) : Uses S (first S A B) := by
  intro x y t
  unfold first
  have h (i : ι) := skipped S A i x y (fun _ u => t _ (mem_erase.mp u).2)
  apply propext
  simp_rw [h]
  exact exists_congr fun i => and_congr_right fun u => by rw [t _ u]

theorem same_first (u : i∈S) (v : j∈S) (w : A (x i)) (z : A (x j))
    (a : skips S A i x) (b : skips S A j x) : i=j :=
  le_antisymm (le_of_not_gt (fun h => a _ v h z)) (le_of_not_gt (fun h => b _ u h w))

theorem no_first : ¬first S A A x ↔ ∀ i∈S, ¬A (x i) := by
  refine ⟨fun h i m u => ?_,by rintro h ⟨i,m,u,_⟩;exact h _ m u⟩
  let T := S.filter (fun j => A (x j))
  have k : T.Nonempty := ⟨i,mem_filter.mpr ⟨m,u⟩⟩
  obtain ⟨j,r⟩ := mem_filter.mp (min'_mem T k)
  exact h ⟨_,j,r,fun b e v t => v.not_ge (min'_le T b (mem_filter.mpr ⟨e,t⟩))⟩

def trials (μ : Lottery (ι → α)) (S : Finset ι) (A : α → Prop) :=
  ∑ i∈S, μ.prob (skips S A i)

theorem trials_pos (μ : Lottery (ι → α)) (S : Finset ι) (A : α → Prop) :
    0≤trials μ S A := sum_nonneg fun _ _ => μ.prob_pos _

namespace IID
variable (a : IID p μ)
include a

theorem first_law (S : Finset ι) (e : ∀ x, B x → A x) :
    μ.prob (first S A B)=p.prob B*trials μ S A := by
  unfold first trials
  rw [union_exact μ S (fun i x => B (x i) ∧ skips S A i x) ?_,mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [a.events (depend_one i B) (skipped S A i)
      (disjoint_singleton_left.mpr (notMem_erase _ _))]
    exact congrArg (· * _) (a.coordinate i (fun u => flag (B u)))
  rintro x i j m n ⟨u,h⟩ ⟨v,t⟩
  exact same_first m n (e _ u) (e _ v) h t

theorem any_law (S : Finset ι) (A : α → Prop) :
    p.prob A*trials μ S A=1-(1-p.prob A)^S.card := by
  have h : 1-μ.prob (first S A A)=(1-p.prob A)^S.card := by
    rw [←μ.complement,same_prob _ (fun _ => no_first)]
    simpa only [p.complement,prod_const] using a.rectangle S (fun _ x => ¬A x)
  rw [←a.first_law S (fun _ h => h)]
  linarith

end IID
end
end Barrier.Sampling

