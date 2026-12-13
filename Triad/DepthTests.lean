import Triad.NineWins

/-! Depth trials in one section. Only the relevant initial segment
of the tag needs to be considered, even for a universal test. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {g s t : ℕ} {U α : Type}
open Timeline.Job
variable {P : Plot U g s t} {z : Box} {u : U} {l : Block s} {c : Color}
  {X : Field g s} {k : ℕ} {r : Rates} {μ : Lottery (Field g s)}
variable {tag : α → Tag s} {W : Gaps α g} {M : Lift.Mask g}

open Layout

def depths (s n m : ℕ) : Finset (Fin s) := univ.filter (fun j => n≤j.val ∧ j.val<m)
theorem depth_count {n m : ℕ} (e : m≤s) : (depths s n m).card=m-n := by
  rw [←Nat.card_Ico]
  refine card_bij (fun j _ => j.val) (fun j a => mem_Ico.mpr (mem_filter.mp a).2)
    (fun _ _ _ _ h => Fin.ext h) ?_
  intro j a
  have p := mem_Ico.mp a
  exact ⟨⟨j,p.2.trans_le e⟩,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩

def places (P : Plot U g s t) (z : Box) :=
  depths s (P.limit (z.height-1)) (P.limit z.height)
def point (P : Plot U g s t) (z : Box) (u : U) (x : Tag s) (j : Fin s) :=
  struck P z u (Triad.key x j) (x j)
def scarce (P : Plot U g s t) (z : Box) (u : U) (x : Tag s) (X : Field g s) :=
  ((places P z).filter (fun j => point P z u x j X)).card < 9
def weak (P : Plot U g s t) (z : Box) (X : Field g s) :=
  ∃ u, P.allowed z u ∧ ∃ x, scarce P z u x X

theorem depth_apart (P : Plot U g s t) (z : Box) (u : U) (x : Tag s) :
    (↑(places P z) : Set (Fin s)).PairwiseDisjoint
      (fun j => roll P z u (Triad.key x j)) :=
  fun _ _ _ _ e => disjoint_left.mpr fun _ m n =>
    e (Triad.key_injective x (roll_unique m n).2.2)

theorem crop_scarce {x : Tag s} (h : scarce P z u x X) :
    scarce P z u (spread s (crop (P.limit z.height) x)) X := by
  unfold scarce at *
  have a (j : Fin s) (q : j∈places P z) :
      point P z u (spread s (crop (P.limit z.height) x)) j X ↔ point P z u x j X := by
    have v := (mem_filter.mp q).2.2
    have t := Triad.key_eq j (x:=spread s (crop (P.limit z.height) x)) (y:=x)
      (fun i e => from_crop _ i (Nat.lt_trans e v))
    rw [point,point,t,from_crop x j v]
  rwa [filter_congr a]

theorem Models.grade (e : Models X tag W M) (h : ¬weak P z X) :
    9≤P.grade tag W M z := by
  refine Plot.floor_le le_rfl fun u l x => ?_
  have w : ¬scarce P z u x X := fun t => h ⟨_,l,_,t⟩
  exact (le_of_not_gt w).trans (card_le_card (fun _ p => e.wins (mem_filter.mp p).2))

def family (P : Plot U g s t) (a : Branch) : Finset (Fin g) :=
  univ.filter (fun j => ∃ v, j∈P.raw v ∧ v.1.address=a)

theorem family_apart (P : Plot U g s t) (E : Finset Branch) :
    (↑E : Set Branch).PairwiseDisjoint (family P) := by
  intro a _ b _ ne
  apply disjoint_left.mpr
  intro i p q
  obtain ⟨v,m,f⟩ := (mem_filter.mp p).2
  obtain ⟨w,n,t⟩ := (mem_filter.mp q).2
  rw [P.disjoint _ _ _ m n] at f
  exact ne (f.symm.trans t)

theorem weak_on (P : Plot U g s t) (z : Box) : Uses (family P z.address) (weak P z) := by
  intro X Y a
  have t (u : U) (x : Tag s) (j : Fin s) : point P z u x j X=point P z u x j Y := by
    refine struck_depends _ _ _ _ _ _ _ (fun i q => a _ ?_)
    obtain ⟨k,_,m⟩ := mem_biUnion.mp q
    exact mem_filter.mpr ⟨mem_univ _,(z,u,Triad.key x j,k),m,rfl⟩
  unfold weak scarce
  simp_rw [t]

end
end Barrier.Sampling

