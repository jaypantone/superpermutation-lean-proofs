import Triad.Deviations

/-! Tapes of reflected digits, which are the actual inputs of
the suffix matching test in chronological orientation. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}
open Timeline.Job
variable {P : Plot U g s t} {z : Box} {u : U} {l : Block s} {c : Color}
  {X : Field g s} {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}

def batch (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (j : Fin t) :=
  P.raw (z,u,l,j)

def roll (P : Plot U g s t) (z : Box) (u : U) (l : Block s) :=
  univ.biUnion (batch P z u l)

def prints (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (w : Tape t) (X : Field g s) :=
  ∀ j∈univ, ink (batch P z u l j) l (opp (w j)) X

def struck (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (c : Color) (X : Field g s) :=
  ∃ w : Tape t, w∉missed t (opp c) ∧ prints P z u l w X

theorem batch_unique {j b : Fin t} {a : Fin g}
    (h : a∈batch P z u l j) (e : a∈batch P z u l b) : j=b :=
  congrArg (fun q => q.2.2.2) (P.disjoint _ _ _ h e)

theorem roll_unique {w : Box} {v : U} {m : Block s} {a : Fin g}
    (h : a∈roll P z u l) (e : a∈roll P w v m) : z=w ∧ u=v ∧ l=m := by
  obtain ⟨i,_,b⟩ := mem_biUnion.mp h
  obtain ⟨j,_,d⟩ := mem_biUnion.mp e
  have y := P.disjoint (z,u,l,i) (w,v,m,j) _ b d
  simp only [Prod.mk.injEq] at y
  exact ⟨y.1,y.2.1,y.2.2.1⟩

theorem struck_depends (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (c : Color) :
    Uses (roll P z u l) (struck P z u l c) := by
  intro x y e
  unfold struck prints
  have h (j : Fin t) (b : Color) := ink.depends (batch P z u l j) l b x y
    (fun _ t => e _ (mem_biUnion.mpr ⟨j,mem_univ _,t⟩))
  simp_rw [h]

theorem struck_cases (h : ¬struck P z u l c X) :
    (∃ j∈univ, ¬painted (batch P z u l j) l X) ∨
    (∃ w∈missed t (opp c), prints P z u l w X) := by
  by_cases e : ∀ j, painted (batch P z u l j) l X
  · choose d _ b using e
    let w : Tape t := fun j => opp (d j)
    have a : prints P z u l w X := fun j _ => by simp only [w,opp_opp]; exact b j
    exact Or.inr ⟨w,by_contra fun t => h ⟨w,t,a⟩,a⟩
  push Not at e
  obtain ⟨j,y⟩ := e
  exact Or.inl ⟨_,mem_univ _,y⟩

namespace IID
variable (a : IID (r.cell s (k+3)) μ)
include a

theorem print_upper (P : Plot U g s t) (z : Box) (u : U) (l : Block s) (w : Tape t) :
    μ.prob (prints P z u l w)≤1/3^t := by
  have h : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (batch P z u l) :=
    fun _ _ _ _ e => disjoint_left.mpr fun _ m n => e (batch_unique m n)
  unfold prints
  rw [a.all (f:=batch P z u l) (E:=fun j => ink (batch P z u l j) l (opp (w j)))
    (fun _ _ => ink.depends _ _ _) h]
  apply le_trans (prod_upper univ _ (fun _ _ => μ.prob_pos _) (fun _ _ => a.ink_upper _ _ _))
  simp

theorem test_bound {p : ℝ} (c : Color)
    (e : ∀ j, μ.prob (fun x => ¬painted (batch P z u l j) l x)≤p) :
    μ.prob (fun x => ¬struck P z u l c x)≤t*p+(missed t (opp c)).card*(1/3^t) := by
  refine (two_events μ _ _ (fun _ h => struck_cases h)).trans (add_le_add ?_ ?_)
  · simpa only [card_univ,Fintype.card_fin] using bounded_union μ univ
      (fun j x => ¬painted (batch P z u l j) l x) (fun j _ => e j)
  exact bounded_union μ _ (prints P z u l) (fun _ _ => a.print_upper _ _ _ _ _)

end IID
end
end Barrier.Sampling

