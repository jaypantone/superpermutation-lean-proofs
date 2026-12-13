import Triad.EventLaws

/-! The digits of a uniform tag are independent. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

theorem same_prob (p : Lottery α) {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    p.prob P=p.prob Q := congrArg p.prob (funext fun x => propext (h x))

theorem atom_sum [Fintype α] (p : Lottery α) (f : α → ℝ) :
    p.avg f=∑ x, f x*p.prob (fun y => y=x) := by
  simp only [Lottery.prob,←p.mul]
  rw [←p.sum univ (fun x y => f x*flag (y=x))]
  refine p.congr fun y => ?_
  rw [sum_eq_single_of_mem y (mem_univ _) (fun x _ h => by simp [flag,Ne.symm h])]
  simp [flag]

theorem atom_ext [Fintype α] {v : Lottery α}
    (h : ∀ x, p.prob (fun y => y=x)=v.prob (fun y => y=x)) : p=v := by
  have w : p.avg=v.avg := by
    funext f
    rw [atom_sum p,atom_sum v]
    simp_rw [h]
  cases p;cases v;congr

theorem uniform_atom [Fintype α] [Nonempty α] (x : α) :
    (Lottery.all α).prob (fun y => y=x)=1/(Fintype.card α:ℝ) := by
  simp [Lottery.prob,Lottery.all_avg,flag]

theorem uniform_iid (ι α : Type) [DecidableEq ι] [Fintype ι] [Fintype α] [Nonempty α] :
    IID (Lottery.all α) (Lottery.all (ι → α)) := by
  obtain ⟨v,t⟩ := iid_exists (ι:=ι) (Finite.all α)
  have e : v=Lottery.all (ι → α) := by
    refine atom_ext fun x => ?_
    rw [t.atom]
    simp only [uniform_atom,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,div_pow,one_pow]
  exact e ▸ t

open Triad
variable {s : ℕ}
def Digit (l : Block s) (c : Color) (x : Tag s) := key x l.level=l ∧ x l.level=c

theorem key_self (l : Block s) : key l.name l.level=l := by
  cases l with
  | mk j u p =>
    unfold key
    congr 1
    funext i
    change (if i < j then u i else 0)=u i
    split
    · rfl
    exact (p _ (by omega)).symm

theorem digit_iff (l : Block s) (c : Color) (x : Tag s) :
    Digit l c x ↔ ∀ j∈Iic l.level, x j=(if j=l.level then c else l.name j) := by
  constructor
  · rintro ⟨h,d⟩ j m
    by_cases e : j=l.level
    · simp [e,d]
    have v := congrArg (fun k => k.name j) h
    have u := (mem_Iic.mp m).lt_of_ne e
    simpa only [key,ite_eq_left u,ite_eq_right e] using v
  intro h
  constructor
  · refine (key_eq l.level (y:=l.name) fun i e => ?_).trans (key_self l)
    simpa only [ite_eq_right e.ne] using h i (mem_Iic.mpr e.le)
  simpa using h l.level (mem_Iic.mpr le_rfl)

def digitMass (l : Block s) : ℝ := 1/3^(l.level.val+1)
theorem digit_mass (l : Block s) (c : Color) :
    (Lottery.all (Tag s)).prob (Digit l c)=digitMass l := by
  rw [same_prob _ (fun x => digit_iff l c x)]
  have e := (uniform_iid (Fin s) Color).rectangle (Iic l.level)
    (fun j y => y=(if j=l.level then c else l.name j))
  simpa only [uniform_atom,Color,Fintype.card_fin,prod_const,Fin.card_Iic,div_pow,one_pow,
    Nat.cast_ofNat,digitMass] using e

end
end Barrier.Sampling

