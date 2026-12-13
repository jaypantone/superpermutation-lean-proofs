import Triad.LayoutDone

/-! Independent draws from any finite experiment. For use with
lists of bounded but variable length, no fintype of all outcomes
is assumed. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

def Finite (p : Lottery α) : Prop :=
  ∀ {β : Type} (q : Lottery β) (f : α → β → ℝ),
    p.avg (fun x => q.avg (f x))=q.avg (fun y => p.avg fun x => f x y)

theorem Finite.pure (x : α) : Finite (Lottery.pure x) := fun _ _ => rfl

theorem Finite.bind {r : α → Lottery β} (hp : Finite p) (hr : ∀ x, Finite (r x)) :
    Finite (p.bind r) := by
  intro γ t f
  change p.avg (fun x => (r x).avg (fun y => t.avg (f y)))=_
  simp_rw [show ∀ x, (r x).avg (fun y => t.avg (f y)) =
    t.avg (fun z => (r x).avg (fun y => f y z)) from fun x => hr x t f]
  exact hp t (fun x z => (r x).avg (fun y => f y z))

theorem Finite.map (hp : Finite p) (f : α → β) : Finite (p.map f) :=
  hp.bind (fun _ => Finite.pure _)

theorem Finite.uniform {u : Finset α} (a : u.Nonempty) : Finite (Lottery.uniform u a) :=
  fun t f => (t.uniform_swap a (fun x y => f y x)).symm

theorem Finite.all (α : Type) [Fintype α] [Nonempty α] : Finite (Lottery.all α) :=
  Finite.uniform _

def refresh (p : Lottery α) (μ : Lottery (ι → α)) (i : ι) :=
  ∀ f, μ.avg (fun x => p.avg (fun y => f (Function.update x i y)))=μ.avg f

theorem refresh_new (μ : Lottery (ι → α)) (p : Lottery α) (i : ι) :
    refresh p (μ.bind fun x => p.map (fun y => Function.update x i y)) i := by
  intro f
  change μ.avg (fun x => p.avg (fun y => p.avg (fun z =>
    f (Function.update (Function.update x i y) i z))))=_
  simp only [Function.update_idem,p.const]
  rfl

theorem refresh_keep (h : refresh p μ i) (a : Finite p) (t : i≠j) :
    refresh p (μ.bind fun x => p.map (fun y => Function.update x j y)) i := by
  intro f
  let g (x : ι → α) := p.avg (fun z => f (Function.update x j z))
  change μ.avg (fun x => p.avg (fun y => p.avg (fun z =>
    f (Function.update (Function.update x j y) i z))))=μ.avg g
  rw [←h g]
  refine μ.congr fun x => ?_
  rw [a p (fun y z => f (Function.update (Function.update x j y) i z))]
  unfold g
  simp only [Function.update_comm t]

structure IID (p : Lottery α) (μ : Lottery (ι → α)) : Prop where
  resample : ∀ i, refresh p μ i

theorem iid_exists [Fintype ι] (e : Finite p) : ∃ μ : Lottery (ι → α), IID p μ := by
  suffices h : ∀ S : Finset ι, ∃ μ : Lottery (ι → α), ∀ i∈S, refresh p μ i by
    obtain ⟨μ,t⟩ := h univ
    exact ⟨μ,⟨fun i => t i (mem_univ _)⟩⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x,_⟩ := p.choice (fun _ => 0)
    exact ⟨Lottery.pure (fun _ => x),by simp⟩
  | @insert i S h ih =>
    obtain ⟨μ,t⟩ := ih
    refine ⟨μ.bind (fun x => p.map (fun y => Function.update x i y)),?_⟩
    intro j u
    rcases mem_insert.mp u with rfl|l
    · exact refresh_new μ p _
    exact refresh_keep (t _ l) e (by rintro rfl;contradiction)

end
end Barrier.Sampling

