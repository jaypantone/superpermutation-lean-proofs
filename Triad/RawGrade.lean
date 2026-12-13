import Triad.Snapshots

/-! A trial depends only on its assigned raw gaps. Neither dummy
pairs nor blocked positions enter the probability calculation. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

namespace Plot
variable {α U : Type} {s t g : ℕ} (P : Plot U g s t)
  {f h : Flags g} {r w : Patch U s t} {a b : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}

variable {M L : Mask g} {W V : Gaps α g} (tag : α → Tag s)

def grade (W : Gaps α g) (L : Mask g) (z : Box) :=
  (P.panel (P.flags tag W) L z).grade (P.paint tag W z)

def wins (W : Gaps α g) (L : Mask g) (z : Box) (u : U) (x : Tag s) :=
  (P.panel (P.flags tag W) L z).hits (P.paint tag W z) u x

def sameOn (W V : Gaps α g) (r : Patch U s t) :=
  ∀ a∈P.raw r, P.flags tag W a=P.flags tag V a ∧
    (P.flags tag W a=true → W a=V a)

variable {P tag}
theorem sameOn.pick (m : P.sameOn tag W V r) :
    P.pick (P.flags tag W) r a ↔ P.pick (P.flags tag V) r a :=
  pick.iff_of (fun _ e => (m _ e).1)

theorem sameOn.read (m : P.sameOn tag W V r) : P.read tag W r=P.read tag V r := by
  by_cases p : ∃ j, P.pick (P.flags tag W) r j
  · obtain ⟨a,p⟩ := p
    rw [p.pair,(m.pick.mp p).pair,(m _ p.raw).2 p.passes]
  have e : ¬∃ j, P.pick (P.flags tag V) r j := by
    rintro ⟨j,e⟩
    exact p ⟨j,m.pick.mpr e⟩
  rw [Plot.read,Plot.read,dite_eq_right p,dite_eq_right e]

theorem sameOn.eq (m : ∀ a∈P.raw r, W a=V a) : P.sameOn tag W V r :=
  fun a e => ⟨by simp only [flags,m a e],fun _ => m a e⟩

theorem sameOn.empty {x : α} (q : W a=[x]) : P.sameOn tag W (emptyAt W a) r := by
  intro j _
  refine ⟨congrFun (empty_same q) _,?_⟩
  intro v
  by_cases t : j=a
  · subst j
    simp [flags,test,Accept,q] at v
  simp [emptyAt,t]

theorem preserve {x : Tag s} {j : Fin s} (m : M≤L)
    (e : ∀ k, P.sameOn tag W V (z,u,Triad.key x j,k))
    (q : j∈P.wins tag W L z u x) : j∈P.wins tag V M z u x := by
  obtain ⟨a,b,d⟩ := mem_filter.mp q
  refine mem_filter.mpr ⟨a,?_,?_⟩
  · intro k
    obtain ⟨i,p,w⟩ := b k
    exact ⟨i,(e k).pick.mp p,Nat.eq_zero_of_le_zero (le_trans (m i) w.le)⟩
  have ep : Panel.path (P.paint tag W z) u x j=Panel.path (P.paint tag V z) u x j := by
    funext k
    simp only [Panel.path,paint,(e k).read]
  simpa only [active,invPath,ep] using d

theorem floor_le {n : ℕ} (bound : n≤9)
    (h : ∀ u, P.allowed z u → ∀ x, n≤(P.wins tag W L z u x).card) :
    n≤P.grade tag W L z := by
  rcases (P.panel (P.flags tag W) L z).grade_spec (P.paint tag W z) with e|⟨u,t,x,d⟩
  · exact bound.trans e.ge
  exact (h u t x).trans d.le

theorem score_ge (t : P.allowed z u) (x : Tag s) :
    P.grade tag W L z≤(P.wins tag W L z u x).card :=
  Panel.grade_le _ _ _ _ t
theorem ceiling : P.grade tag W L z≤9 := Panel.clipped _ _

theorem monotonic (m : M≤L) (same : ∀ r, P.sameOn tag W V r) :
    P.grade tag W L z≤P.grade tag V M z := by
  apply floor_le ceiling
  intro u e x
  refine (score_ge e x).trans (card_le_card ?_)
  exact fun _ q => preserve m (fun _ => same _) q

end Plot
end
end Barrier.Lift

