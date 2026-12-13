import Triad.Floor
import Mathlib.Data.Fintype.EquivFin

/-! Concrete realization of the chronological order for a finite set of
boxes. Coordinates are ranks for comparisons. Unused coordinates can
be discarded before assigning actual gaps. -/
namespace Barrier.Circle
noncomputable section
open Timeline Timeline.Job Triad Finset
open scoped Classical

def orderKey (z : Box) : Key :=
  (Job.mk z.level z.kind z.terminal 0 0 z.address).key z.height

theorem realized (p : Job) {h : ℕ} (lo : p.d ≤ h) :
    orderKey (p.box h)=p.key h := by
  funext i
  by_cases d : h ≤ i
  · simp only [orderKey,Job.box,Job.key,Job.slot,Job.rank,d,Nat.le_trans lo d,and_self,ite_true]
    rfl
  simp only [orderKey,Job.box,Job.key,Job.slot,Job.rank,d,ite_false]
  rfl

def rankOn (S : Finset Box) (z : Box) :=
  (S.filter (fun w => Before (orderKey w) (orderKey z))).card

theorem rank_lt {S : Finset Box} {x y : Box} (live : x ∈ S)
    (e : Before (orderKey x) (orderKey y)) : rankOn S x < rankOn S y := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro v h
    obtain ⟨s,h⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨s,h.trans e⟩
  intro bad
  have u := bad (mem_filter.mpr ⟨live,e⟩)
  exact Before.irrefl (mem_filter.mp u).2

def join {m : ℕ} (x : ℕ) (i : Fin m) := m*x+i.val

theorem join_lower {m x y : ℕ} (e : x<y) (i : Fin m) : join x i < m*y := by
  have hi : m*(x+1) ≤ m*y := Nat.mul_le_mul_left m e
  rw [Nat.mul_succ] at hi
  unfold join
  omega

theorem join_lt {m x y : ℕ} (e : x<y) (i j : Fin m) : join x i < join y j :=
  Nat.lt_of_lt_of_le (join_lower e i) (Nat.le_add_right _ _)

theorem join_inj {m x y : ℕ} {i j : Fin m} (e : join x i=join y j) : x=y ∧ i=j := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((join_lt h i j).ne e).elim
  · subst x; unfold join at e; exact ⟨rfl,Fin.ext (Nat.add_left_cancel e)⟩
  exact ((join_lt h j i).ne e.symm).elim

def blockNo (S : Finset Box) (z : Box) : Fin (S.card+1) :=
  if p : z ∈ S then ⟨(Fintype.equivFin (↥S) ⟨z,p⟩).val,by
    have := (Fintype.equivFin (↥S) ⟨z,p⟩).isLt
    simp only [Fintype.card_coe] at this
    omega⟩ else ⟨S.card,by omega⟩

def ordinal (S : Finset Box) (z : Box) := join (rankOn S z) (blockNo S z)

theorem ordinal_lt {S : Finset Box} {x y : Box} (live : x∈S)
    (e : Before (orderKey x) (orderKey y)) : ordinal S x < ordinal S y :=
  join_lt (rank_lt live e) _ _

theorem ordinal_inj {S : Finset Box} {x y : Box} (l : x∈S) (r : y∈S)
    (e : ordinal S x = ordinal S y) : x=y := by
  have v := congrArg Fin.val (join_inj e).2
  simp only [blockNo,dite_eq_left l,dite_eq_left r] at v
  exact congrArg Subtype.val ((Fintype.equivFin (↥S)).injective (Fin.ext v))

end
end Barrier.Circle

