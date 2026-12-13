import Triad.RawGrade

/-! One changed gap can change the selected site of its subblock.
It still costs at most one depth in every box test. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

namespace Plot
variable {α U : Type} {s t g : ℕ} (P : Plot U g s t)
  {f h : Flags g} {r w : Patch U s t} {a b : Fin g}
  {z : Box} {u : U} {i : Site s t} {l : Block s} {k : Fin t}

variable {P} {M L : Mask g} {W V : Gaps α g} {tag : α → Tag s} {j : Fin g}

theorem lose_at_most (m : M≤L) (v : ∀ i, i≠j → V i=W i) (x : Tag s) :
    (P.wins tag W L z u x).card≤(P.wins tag V M z u x).card+1 := by
  by_cases e : ∃ r, j∈P.raw r
  · obtain ⟨r,p⟩ := e
    refine le_trans (card_le_card ?_) (card_insert_le r.2.2.1.level (P.wins tag V M z u x))
    intro d h
    rw [mem_insert]
    by_cases ne : d=r.2.2.1.level
    · exact .inl ne
    refine .inr (preserve m (fun k => sameOn.eq ?_) h)
    intro a b
    refine (v _ ?_).symm
    rintro rfl
    exact ne (congrArg (fun r : Patch U s t => r.2.2.1.level) (P.disjoint _ _ _ b p))
  refine le_trans (card_le_card ?_) (Nat.le_succ _)
  refine fun d h => preserve m (fun k => sameOn.eq ?_) h
  exact fun a b => (v _ (by rintro rfl;exact e ⟨_,b⟩)).symm

theorem grade_loss (m : M≤L) (v : ∀ i, i≠j → V i=W i) :
    P.grade tag W L z≤P.grade tag V M z+1 := by
  rcases (P.panel (P.flags tag V) M z).grade_spec (P.paint tag V z) with e|⟨u,t,x,d⟩
  · exact ceiling.trans (e.ge.trans (Nat.le_succ _))
  exact ((score_ge t x).trans (lose_at_most m v x)).trans (Nat.add_le_add_right d.le 1)

def gauges (P : Plot U g s t) (tag : α → Tag s) (K : Arity) (c : Tail.Config)
    (leaves : Finset Branch) : Gauge α g := ⟨K,c,leaves,P.grade tag⟩

theorem stable (P : Plot U g s t) (tag : α → Tag s) (K : Arity) (c : Tail.Config)
    (leaves : Finset Branch) : (P.gauges tag K c leaves).Stable where
  close _ _ _ v _ _ m _ := grade_loss m v
  delete _ _ _ e _ _ m _ := monotonic m fun _ => sameOn.empty e

end Plot
end
end Barrier.Lift

