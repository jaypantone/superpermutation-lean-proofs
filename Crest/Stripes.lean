import Crest.Deviation
import Radius.Alternation
import Round4.BlockCollisions
import Round4.PhysicalCatalogue

/-! An alternating sum measured on the stationary guards.
The increment made by a cut at x has absolute value at most one. -/
namespace Crest
open Finset Radius Round4.Catalogue Round4.GuardSampling
variable {k M d r : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

theorem partial_sum (m : ℕ) :
    (∑ i ∈ range m, (-1 : ℤ)^i) = ((m%2:ℕ):ℤ) := by
  suffices h : ∀ n : ℕ, (∑ i ∈ range n, (-1 : ℤ)^i) = ((n%2:ℕ):ℤ) ∧
      (-1 : ℤ)^n = 1 - 2*((n%2:ℕ):ℤ) from (h m).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,ih.1,ih.2]
    rcases show (n%2=0 ∧ (n+1)%2=1) ∨ (n%2=1 ∧ (n+1)%2=0) by omega with ⟨p,q⟩|⟨p,q⟩ <;>
      rw [p,q] <;> norm_num

def rank (y : Fin k → Fin M) := ord (fun i => (y i).val)
noncomputable def stripe (y : Fin k → Fin M) (x : ZMod M) : ℤ :=
  ∑ i, (-1:ℤ)^rank y i * (if x.val ≤ (y i).val then 1 else 0)

theorem rank_small (y : Fin k → Fin M) (i : Fin k) : rank y i<k := ord_lt _ _

theorem stripe_bound (y : Fin k → Fin M) (inj : Function.Injective y) (x : ZMod M) :
    |stripe y x| ≤ 1 := by
  classical
  let h : Function.Injective (fun i => (y i).val) := Fin.val_injective.comp inj
  let t := (univ.filter fun i => (y i).val < x.val).card
  have tb : t≤k := by simpa using card_le_univ (univ.filter fun i => (y i).val < x.val)
  have ordx (i) : (y i).val<x.val ↔ rank y i<t := by
    unfold rank ord
    constructor
    · intro b
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_,fun eq => ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hj).2 b⟩
      · have e : i∈univ.filter fun j => (y j).val<x.val := mem_filter.mpr ⟨mem_univ _,b⟩
        rw [←eq] at e
        exact (lt_irrefl _) (mem_filter.mp e).2
    · intro b
      by_contra! a
      exact b.not_ge (card_le_card (fun j hj =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans_le a⟩))
  have total : (∑ i, (-1:ℤ)^rank y i) = (k%2:ℕ) := by
    exact (sum_ord h (fun i => (-1:ℤ)^i)).trans (partial_sum k)
  have less : (∑ i, if (y i).val<x.val then (-1:ℤ)^rank y i else 0) = (t%2:ℕ) := by
    simp_rw [ordx]
    have er : range t=(range k).filter (·<t) := by ext; simp; omega
    rw [←partial_sum,er,sum_filter,←sum_ord h (fun j => if j<t then (-1:ℤ)^j else 0)]
    rfl
  have gap : stripe y x + ((t%2:ℕ):ℤ) = (k%2:ℕ) := by
    rw [←less,←total,stripe,←sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases b : (y i).val<x.val
    · simp [b,b.not_ge]
    · simp [b,le_of_not_gt b]
  rw [abs_le]; omega

noncomputable def sample (y : Fin k → Fin M) (t u : ZMod M) := stripe y (u+t)-stripe y u

theorem sample_mean (y : Fin k → Fin M) (t : ZMod M) :
    ∑ u, sample y t u = 0 := by
  unfold sample
  rw [sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight t) (stripe y)

theorem sample_price (r : ℕ) (p : 1≤r) (n : ℕ) (hn : n≤r)
    (y : Fin k → Fin M) (inj : Function.Injective y) (t : ZMod M) :
    let B := (univ : Finset (Fin n → ZMod M)).filter fun x => (reach r:ℤ) ≤ |∑ i, sample y t (x i)|
    r^32 * B.card ≤ 2*M^n := by
  classical
  intro B
  let f := sample y t
  have mag (a) : |f a|≤2 := by
    exact (abs_sub ..).trans ((add_le_add (stripe_bound y inj (a+t)) (stripe_bound y inj a)).trans (by decide))
  have first := concentrated p hn f (sample_mean y t) mag
  have second := concentrated p hn (fun u => -f u) (by rw [sum_neg_distrib,sample_mean];simp)
    (fun i => by simpa using mag i)
  dsimp only at first second
  rw [ZMod.card] at first second
  let P (g : ZMod M → ℤ) := (univ : Finset (Fin n → ZMod M)).filter fun x => (reach r:ℤ)≤∑ i,g (x i)
  have sub : B⊆P f ∪ P (fun u => -f u) := by
    intro x hx
    have b : (reach r:ℤ)≤|∑ i,f (x i)| := (mem_filter.mp hx).2
    simp only [P,mem_union,mem_filter,mem_univ,true_and,sum_neg_distrib]
    rw [abs_eq_max_neg,le_max_iff] at b; exact b
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans ?_
  rw [Nat.mul_add,two_mul]; exact Nat.add_le_add first second

abbrev SitesDraw (k M : ℕ) [NeZero M] := Fin k ↪ Sites M
def positions (y : SitesDraw k M) := fun i => Round4.AffineBlocks.site y i
theorem positions_inj (y : SitesDraw k M) : Function.Injective (positions y) := by
  intro i j eq; exact y.injective (Subtype.ext (ZMod.val_injective M (congrArg Fin.val eq)))

def Steady (r : ℕ) (q : Shape (d+1) M) (y : Fin (d+2) → Fin M) :=
  ∀ t : ZMod M, |∑ i : Fin (d+1), sample y t (↑(q i.succ).val)| < (reach r:ℤ)

def Reliable (r : ℕ) (q : Shape (d+1) M) : Prop :=
  r^6 * ((univ : Finset (SitesDraw (d+2) M)).filter fun y => ¬Steady r q (positions y)).card ≤
    Fintype.card (SitesDraw (d+2) M)
end Crest
