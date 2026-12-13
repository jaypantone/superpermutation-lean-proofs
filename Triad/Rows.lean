import Triad.Arcs
import Triad.Identify

/-! Placement of a pair of runs relative to the actual search interval.
The neighboring sites may be final jobs above the whole tree, including
the wrap from the last final job back to the first tree job. -/
namespace Barrier.Circle
open Timeline Timeline.Job Triad

structure Arena where
  inside : Box → ℕ → Prop
  ordered : ∀ p u : Job, ∀ h k a b, p.d ≤ h → u.d ≤ k →
    inside (p.box h) a → inside (u.box k) b → Before (p.key h) (u.key k) → a<b

def Arena.Final (A : Arena) (z : ℕ) := ∀ p : Job, ∀ h a, p.d ≤ h → A.inside (p.box h) a → a<z

def Arena.Prev (A : Arena) (f : ℕ → Job) (q a : ℕ) :=
  A.Final a ∨ ∃ p k, p<q ∧ (f p).g ≤ k ∧ k ≤ (f p).b ∧ A.inside ((f p).box k) a

def Arena.NextSite (A : Arena) (f : ℕ → Job) (n q b : ℕ) :=
  A.Final b ∨ ∃ p k, q<p ∧ p<n ∧ (f p).g ≤ k ∧ A.inside ((f p).box k) b

variable {A : Arena} {K : Arity} {H n q k h t ax x y by' s : ℕ} {f : ℕ → Job}

structure Rows (A : Arena) (f : ℕ → Job) (n q k t h ax x s y by' : ℕ) : Prop where
  prev : A.Prev f q ax
  exit : A.inside ((f q).box k) x
  cross : A.inside ((f q).box t) s
  entry : A.inside ((f q).box h) y
  next : A.NextSite f n q by'
  start : (f q).g ≤ k
  left : Visits ax x ⟨s,2⟩
  right : Visits y by' ⟨s,0⟩

theorem Arena.earlier (A : Arena) (a : Walk K H n f) {i j u v p r : ℕ}
    (ij : i < j) (jn : j<n) (ui : (f i).g ≤ u) (ib : u ≤ (f i).b)
    (vj : (f j).g ≤ v) (first : A.inside ((f i).box u) p)
    (second : A.inside ((f j).box v) r) : p<r :=
  A.ordered _ _ _ _ _ _ (Nat.le_trans (a.legal i (by omega)).first ui)
    (Nat.le_trans (a.legal _ jn).first vj) first second (a.ordered ij jn ui ib vj)

namespace Rows
variable (R : Rows A f n q k t h ax x s y by')
include R

theorem meeting (a : Walk K H n f) (qn : q<n) (lo : (f q).g≤t) (hi : t≤(f q).b)
    (hl : (f q).g≤h) (hb : h≤(f q).b) : Meeting ax x y by' s := by
  have dl := (a.legal q qn).first
  refine ⟨?_,?_,R.left,R.right⟩
  · rcases R.prev with final|⟨p,j,pq,g,b,z⟩
    · exact Or.inr ⟨final _ _ _ (Nat.le_trans dl R.start) R.exit,
        final _ _ _ (Nat.le_trans dl lo) R.cross⟩
    exact Or.inl ⟨A.earlier a pq qn g b R.start z R.exit,A.earlier a pq qn g b lo z R.cross⟩
  left
  rcases R.next with final|⟨p,j,pq,pn,g,z⟩
  · exact ⟨final _ _ _ (Nat.le_trans dl lo) R.cross,final _ _ _ (Nat.le_trans dl hl) R.entry⟩
  exact ⟨A.earlier a pq pn lo hi g R.cross z,A.earlier a pq pn hl hb g R.entry z⟩

theorem earlier_height (d : (f q).d ≤ h) (e : h<t) : y<s :=
  A.ordered _ _ _ _ _ _ d (by omega) R.entry R.cross (Job.increasing d e)

theorem later_height (d : (f q).d ≤ t) (e : t<k) : s<x :=
  A.ordered _ _ _ _ _ _ d (by omega) R.cross R.exit (Job.increasing d e)

end Rows

/-- A section is an ordered layout of the prefix blocks at each depth.
Only blocks with the same prefix are compared within a depth. -/
structure Placement (r w : ℕ) where
  gap : Tag r → Slot r w → ℕ
  depths : ∀ p v : Tag r, ∀ i j : Slot r w, i.1 < j.1 → gap p i < gap v j
  prefix_eq : ∀ p v : Tag r, ∀ i j : Slot r w, i.1=j.1 → (∀ l, l < i.1 → p l=v l) → i.2=j.2 → gap p i=gap v j
  order : ∀ p v : Tag r, ∀ i j : Slot r w, i.1=j.1 → (∀ l, l < i.1 → p l=v l) → i.2<j.2 → gap p i<gap v j

end Barrier.Circle

