import Triad.Siblings

/-! From the height bounds to the precise unmasked grade hypotheses
used in the sweep construction. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {S H n j i k l h g t B D L : ℕ} {b d m : Width} {K : Arity} {c : Config}
  {a : Branch} {z : Box} {u : Display} {r : Rates}
namespace Ticketed
variable {F : Ticketed S g n i t} {μ : Lottery (Sampling.Field g F.s)}
variable {α : Type} {X : Sampling.Field g F.s} {x : Branch} {p : Job}
  {tag : α → Tag F.s} {W : Gaps α g} {M : Lift.Mask g}

def lost (F : Ticketed S g n i t) (X : Sampling.Field g F.s) :=
  (Icc 1 F.H).biUnion (fun h => excludes F.K h (F.countFaults h X))

theorem loss (w : ¬F.excess X) : 9*(F.lost X).card≤(branches F.K F.H).card := by
  let f h := excludes F.K h (F.countFaults h X)
  have v : (F.lost X).card≤∑ h∈Icc 1 F.H, (f h).card := card_biUnion_le
  apply le_trans (Nat.mul_le_mul_left _ v)
  rw [mul_sum]
  refine geometric_budget _ _ (fun j l q => loss_level l q ?_ (fault_limit w l q))
  exact F.rooms.dims.below le_rfl q

theorem alive (e : Models X tag W M) (a : x∈branches F.K F.H) (t : x∉F.lost X) :
    GoodLeaf F.K F.H (F.rooms.P.grade tag W M) x := by
  have y := branch_mem.mp a
  refine ⟨y,fun j l q p u d m => le_trans (by decide : 6≤9) (e.grade ?_)⟩
  intro b
  have v := tree_box F.rooms.dims u d q
  obtain ⟨ad,localB⟩ := layer_iff.mp (boxes_iff.mp v).2.2
  have h : (p.box j).address∈F.countFaults j X :=
    mem_filter.mpr ⟨ad,⟨_,localB,b⟩⟩
  refine t (mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨l,q⟩,excluded y q h ?_⟩)
  intro i r
  rw [box]
  dsimp
  rw [ite_eq_left (And.intro r.le (d.trans r.le))]
  exact m i r

theorem top_nine (w : ¬F.excess X) (e : Models X tag W M) (b : Rig.topBoxes F.K F.c z) :
    9≤F.rooms.P.grade tag W M z := by
  obtain ⟨t,r⟩ := top_box F.rooms.dims b
  obtain ⟨v,q⟩ := layer_iff.mp (boxes_iff.mp t).2.2
  rw [r] at v q
  exact e.grade fun h => root_pass w v ⟨_,q,h⟩

theorem health (w : ¬F.excess X) (e : Models X tag W M)
    (A : Gap.Labels α) (l : 1≤A.size) : (F.press tag A l).test.healthy W M := by
  refine ⟨fun _ b => top_nine w e b,?_⟩
  let Y := (F.press tag A l).test.green W M
  have h : branches F.K F.H ⊆ F.lost X ∪ Y := by
    intro x p
    by_cases v : x∈F.lost X
    · exact mem_union_left _ v
    exact mem_union_right _ (mem_filter.mpr ⟨p,alive e p v⟩)
  have a := (card_le_card h).trans (card_union_le _ _)
  have b := loss w
  change (branches F.K F.H).card≤2*Y.card
  omega

end Ticketed
end
end Barrier.Lift.Growth

