import Triad.Played

/-! Uniform lower bound for every mask beneath the true outside
occupancies. The loss from the residue and eight bits is 1536.
The remaining quantity is purely the density of leaf encodings. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Gap
namespace Played
variable {α Z : Type} {g k : ℕ} (J : Played α g k Z)
  {W : Gaps α g} {L M : Mask g} {δ a : ℝ} {r : ℤ} {s : Local α g}

def Ample (J : Played α g k Z) (W : Gaps α g) (L : Mask g) (δ : ℝ) :=
  ∀ i x, W i=[x] → ∀ M, M≤L →
    let s : Local α g := ⟨emptyAt W i,x⟩
    δ≤J.constants.prob (fun z => (J.on s z).select M s)

def acceptance (W : Gaps α g) (M : Mask g) (r : ℤ) :=
  ((Lottery.all Bits).both J.constants).prob (fun v => (J.guides r v.1 v.2).accepts W M)

theorem hit (h : J.Ample W L δ) (m : M≤L)
    (e : r∈prizes W J.rule.lab J.rule.digit) : δ/256≤J.acceptance W M r := by
  obtain ⟨i,v,w⟩ := mem_image.mp e
  obtain ⟨x,p⟩ := List.length_eq_one_iff.mp (mem_filter.mp v).2
  let s : Local α g := ⟨emptyAt W i,x⟩
  have t : J.residue s=r := w
  have y := div_le_div_of_nonneg_right (h i x p M m) (by norm_num : (0:ℝ)≤256)
  rw [←t]
  refine y.trans ((J.boost s (fun b z => (J.guides (J.residue s) b z).select M s)).trans ?_)
  exact Lottery.prob_mono _ (fun _ f => ⟨s.W,s.x,i,single_delete p,f⟩)

def rebate (W : Gaps α g) (δ : ℝ) (r : ℤ) :=
  1-δ/256*flag (r∈prizes W J.rule.lab J.rule.digit)

theorem cost (h : J.Ample W L δ) (r : ℤ) (m : M≤L) :
    J.deal.r.prob (fun v => ¬ (J.deal.guide r v).accepts W M)≤J.rebate W δ r := by
  rw [Lottery.complement]
  apply sub_le_sub_left
  by_cases t : r∈prizes W J.rule.lab J.rule.digit
  · rw [flag,ite_eq_left t,mul_one];exact J.hit h m t
  rw [flag,ite_eq_right t,mul_zero]
  exact Lottery.prob_pos _ _

theorem fair (h : J.Ample W L δ) (s : 0≤δ)
    (u : ∀ i j x, x∈W i → x∈W j → i=j)
    (many : J.rule.lab.size≤2*((isolated W).card:ℤ)) :
    J.deal.fair W L (1-δ/1536) := by
  refine ⟨J.rebate W δ,fun _ _ m => J.cost h _ m,?_⟩
  let p := Lottery.uniform J.rule.residues (Rule.room J.size)
  change p.avg (fun r => 1-δ/256*flag (r∈prizes W J.rule.lab J.rule.digit))≤_
  rw [p.sub,p.const,p.mul]
  have t : 1≤6*p.avg (fun r => flag (r∈prizes W J.rule.lab J.rule.digit)) :=
    Rule.sixth_prob J.size u many
  linarith only [mul_le_mul_of_nonneg_left t s]

end Played
end
end Barrier.Lift

