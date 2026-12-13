import Triad.Guide
import Triad.Suppression

/-! After fixing the tags, draw the gap residues in the first
round, and the other constants independently in the second. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage

structure Deal (α : Type) (g k : ℕ) where
  A : Type
  B : Type
  p : Lottery A
  r : Lottery B
  guide : A → B → Guide α g
  safe : ∀ u v, (guide u v).OK k
  fixed : ∀ u v v', (guide u v).check=(guide u v').check

namespace Deal
variable {α : Type} {g k : ℕ}
def fair (d : Deal α g k) (W : Gaps α g) (load : Mask g) (q : ℝ) :=
  ∃ f : d.A → ℝ, (∀ u M, M≤load → d.r.prob (fun v => ¬ (d.guide u v).accepts W M)≤f u) ∧
    d.p.avg f≤q
def initial (d : Deal α g k) (s : Local α g) :=
  d.p.avg (fun u => d.r.prob (fun v => (d.guide u v).launch s))
end Deal

abbrev Pool (β : ℕ → Type) (g k : ℕ) := (i : ℕ) → Deal (β i) g k

namespace Pool
variable {α : Type} {β : ℕ→Type} {g k i : ℕ} (d : Pool β g k)

abbrev First (d : Pool β g k) := (i : ℕ) → (d i).A
abbrev Second (d : Pool β g k) := (i : ℕ) → (d i).B

def make (x : d.First) (y : d.Second) : Design β g k :=
  Design.combine (fun i => (d i).guide (x i) (y i)) (fun i => (d i).safe _ _)
def sample (n : ℕ) : Lottery (Design β g k) :=
  (Lottery.draws (fun i => (d i).p) n).bind fun x =>
    (Lottery.draws (fun i => (d i).r) n).map (d.make x)

def tests (x : d.First) (i : ℕ) := ((d i).guide (x i) (d i).r.defaultOf).check
def use (F : Fleet α β) (W : Gaps α g) (j : Option ℕ) (i : ℕ) (x : d.First) :=
  mask (Policy.occupancy (F.data W))
    (fun l => (d.tests x l).corrected (F.data W l)) ((range F.count).erase i) (adjust i j)
def rejects (F : Fleet α β) (W : Gaps α g) (j : Option ℕ) (i : ℕ) (x : d.First) (v : (d i).B) :=
  ¬ ((d i).guide (x i) v).accepts (F.data W i) (d.use F W j i x)

variable {d} {n : ℕ} {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {j : Option ℕ}

theorem equal (x : d.First) (y : d.Second) :
    ((d.make x y).R.policy F.count).used (F.data W) i j=d.use F W j i x := by
  have q : ((d.make x y).R.policy F.count).fixed (F.data W)=
      fun l => (d.tests x l).corrected (F.data W l) := by
    funext l
    change ((d l).guide (x l) (y l)).check.corrected _=_
    rw [(d l).fixed _ _ (d l).r.defaultOf];rfl
  rw [Policy.used,q]
  rfl

theorem below (x : d.First) : d.use F W j i x≤F.load i W := by
  rw [← equal x (fun l => (d l).r.defaultOf)]
  exact ((d.make x _).R.policy F.count).below (F.data W) i j

theorem reject (x : d.First) (y : d.Second) :
    ¬ ((d.make x y).R.policy F.count).test (F.data W) i j ↔
      d.rejects F W j i x (y i) := by
  rw [Policy.test,equal]
  rfl

end Pool
end
end Barrier.Lift

