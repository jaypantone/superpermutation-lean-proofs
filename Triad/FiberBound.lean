import Triad.RecoverTags

/-! Transfer any failure test on the array of gaps, weighted by
all rooted orders and all labelings of the track. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift Assemble
variable {α : Type} {B : ℕ → Type} {g A b s i : ℕ} {a D E : List α} {o : α}
    {F : Fleet α B} [Fintype (B i)] {τ σ : B i → Tag s} {X : Field g s}

def casesOf (F : Fleet α B) (a : List α) (o : α) (i : ℕ) [Fintype (B i)]
    (Q : (B i → Tag s) → Gaps (B i) g → Lift.Mask g → Prop) :=
  ((orders a o) ×ˢ univ).filter
    (fun w : Pairing α (B i) s => offTrack F i (Q w.2) w.1)

variable {Q : (B i → Tag s) → Gaps (B i) g → Lift.Mask g → Prop}
  {r : Rates} {μ : Lottery (Field g s)}

theorem case_info {w : Pairing α (B i) s} (v : o∈a) (y : w∈casesOf F a o i Q) :
    w.1.Perm a ∧ offTrack F i (Q w.2) w.1 :=
  by
    obtain ⟨t,l⟩ := mem_filter.mp y
    exact ⟨((mem_orders v).mp (mem_product.mp t).1).2,l⟩

theorem Census.fibers (m : Census F a i g A b) (v : o∈a)
    (u : IID (r.cell s (a.length+3)) μ) (E : Field g s → Prop)
    (h : ∀ X τ W M, Models X τ W M → ¬E X → Q τ W M) :
    (casesOf F a o i Q).card*mass r g A b s≤orderings g A b*μ.prob E := by
  rw [←bins_card m.plain m.anchors m.letters m.outside]
  refine by_labels μ _ _ (relation F i) _ (fun w => records F.anchor (F.belongs i) w.1)
    ?_ (fun _ t => binned _ _ (case_info v t).1)
    (fun _ t _ _ d _ => m.recover_pair (case_info v t).1 d)
  rintro ⟨D,τ⟩ y
  obtain ⟨p,w⟩ := case_info v y
  change D.Perm a at p
  change offTrack F i (Q τ) D at w
  obtain ⟨M,W,rfl,c,k⟩ := w
  refine ⟨observed (F.belongs i) (τ ∘ F.name i) W,flat c _ _,?_,
    u.observed_mass c (F.away i) p _ m.letters m.outside⟩
  exact by_contra fun l => k (h _ _ _ _ (observe_fleet F i W τ) l)

theorem Census.transferred (m : Census F a i g A b) (v : o∈a) (n : 2≤a.length)
    (c : Composition r g A b a.length) (u : IID (r.cell s (a.length+3)) μ)
    (E : Field g s → Prop) (w : (a.length:ℝ)^20*μ.prob E≤2)
    (h : ∀ X τ W M, Models X τ W M → ¬E X → Q τ W M) :
    (a.length:ℝ)^9*(∑ D∈orders a o, (Lottery.all (B i → Tag s)).prob
      (fun τ => offTrack F i (Q τ) D))≤(volume a.length:ℝ) := by
  rw [uniform_sum (orders a o) (fun D τ => offTrack F i (Q τ) D),
    m.wide,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact c.conditioned n (μ.prob_pos _) w (m.fibers v u E h)

end
end Barrier.Sampling

