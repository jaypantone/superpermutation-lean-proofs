import Triad.Scans

/-! Odds and purity of a slot, before making the first-success selection. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}

def request (l : Block s) (c : Color) : Pattern s := [Digit l (up c), Digit l (up (up c))]
def Solid (l : Block s) (c : Color) : Cell s → Prop := scan true (request l c)
def Qualifies (l : Block s) (v : Cell s) := Accept id l (tags v)
def Alone (v : Cell s) := scan true [fun _ => True] v

theorem alone_iff (v : Cell s) : Alone v ↔ (tags v).length=1 ∧ others v=0 := by
  simp [Alone,scan,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,
    List.length_eq_one_iff]

theorem scanned (l : Block s) (c : Color) (v : Cell s) (d : Bool) :
    scan d (request l c) v ↔
    (∃ x y, tags v=[x,y] ∧ Digit l (up c) x ∧ Digit l (up (up c)) y) ∧
      (d=true → others v=0) := by
  simp [scan,request,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
  grind

variable {l : Block s} {v : Cell s} {c b : Color}

theorem Solid.spec (h : Solid l c v) :
    (∃ x y, tags v=[x,y] ∧ Fits id l x y ∧ down (x l.level)=c) ∧ others v=0 := by
  obtain ⟨⟨x,y,e,⟨m,u⟩,n,f⟩,a⟩ := (scanned _ _ _ _).mp h
  exact ⟨⟨x,y,e,⟨m,n,by simp only [id,u,f]⟩,by simp only [u,down_up]⟩,a rfl⟩

theorem Solid.yes (h : Solid l c v) : Qualifies l v := by
  obtain ⟨x,y,e,f,_⟩ := h.spec.1
  exact ⟨x,y,e,f⟩

theorem Solid.unique (h : Solid l c v) (q : Solid l b v) : c=b := by
  obtain ⟨x,y,e,_,d⟩ := h.spec.1
  obtain ⟨u,w,o,_,a⟩ := q.spec.1
  cases List.cons.inj (e.symm.trans o) with
  | intro t _ => exact d.symm.trans (t ▸ a)

theorem Qualifies.inspect (h : Qualifies l v) :
    ∃ c∈(univ : Finset Color), scan false (request l c) v := by
  obtain ⟨x,y,e,m,n,q⟩ := h
  refine ⟨down (x l.level),mem_univ _,(scanned _ _ _ _).mpr ⟨⟨x,y,e,⟨m,?_⟩,n,?_⟩,by simp⟩⟩
  · simp
  simpa only [id,up_down] using q

namespace Rates
variable (r : Rates)

def pairMass (l : Block s) := r.x*r.y^2/3^(2*(l.level.val+1))

theorem isolated (k : ℕ) : (r.cell s (k+2)).prob Alone=r.x*r.y := by
  unfold Alone
  rw [r.bare _ _ (by simp)]
  have e : (Lottery.all (Tag s)).prob (fun _ => True)=1 := by simp [Lottery.prob,flag,Lottery.const]
  rw [cost,cost,e];ring

theorem request_cost (l : Block s) (c : Color) : r.cost (request l c)=r.pairMass l := by
  rw [request,cost,cost,cost,digit_mass,digit_mass,pairMass,mul_comm 2,pow_mul]
  unfold digitMass
  ring

theorem solid_mass (k : ℕ) (l : Block s) (c : Color) :
    (r.cell s (k+3)).prob (Solid l c)=r.pairMass l := by
  rw [Solid,r.bare _ _ (by simp [request]),r.request_cost]

theorem qualifies_lower (k : ℕ) (l : Block s) :
    r.pairMass l≤(r.cell s (k+3)).prob (Qualifies l) := by
  rw [←r.solid_mass k l 0]
  exact Lottery.prob_mono _ (fun _ q => q.yes)

theorem qualifies_upper (k : ℕ) (l : Block s) :
    (r.cell s k).prob (Qualifies l)*(1-r.z)^3≤3*r.pairMass l := by
  let E (c : Color) := scan false (request l c)
  let p := r.cell s k
  have e := (p.prob_mono (P:=Qualifies l) (fun _ h => h.inspect)).trans (p.union univ E)
  refine (mul_le_mul_of_nonneg_right e (pow_nonneg (sub_nonneg.mpr r.less.le) 3)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _ : Color, r.pairMass l := by
      refine sum_le_sum fun c _ => ?_
      exact (r.loose k (request l c) (by simp [request])).trans (r.request_cost l c).le
    _ = _ := by simp [Color]

end Rates
end
end Barrier.Sampling

