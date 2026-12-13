import Triad.Fleet

/-! Apply the descending mask before inserting the mobile. A claim
records sufficient data from one winning insertion. The same mask
and priority are forced at every permitted insertion in its class. -/
namespace Barrier.Lift
noncomputable section
open Gap Tracks Passage
open scoped Classical
abbrev Mask (g : ℕ) := Fin g → ℕ

structure Contest (β : ℕ→Type) (g : ℕ) where
  check : (i : ℕ) → Test (β i) (Fin g)
  select : (i : ℕ) → Mask g → Gaps (β i) g → β i → Prop
  valid : ∀ i M U x, select i M U x →
    (check i).lab.check (check i).digit U=(check i).residue

def behind (N i : ℕ) := List.range' (i+1) (N-(i+1))
theorem split_range {N i : ℕ} (h : i<N) :
    List.range N=List.range i++i::behind N i := by
  rw [List.range_eq_range',List.range_eq_range' (n:=i),behind,←List.range'_succ,
    show i=i+0 by omega]
  simpa only [Nat.zero_add,Nat.add_zero,Nat.one_mul,show i+(N-(i+1)+1)=N by omega] using
    (List.range'_append (step:=1) (s:=0) (m:=i) (n:=N-(i+1)+1)).symm

theorem high (N i : ℕ) : ∀ j∈behind N i, i<j := by
  intro j m
  obtain ⟨_,_,h⟩ := List.mem_range'.mp m
  omega

namespace Contest
variable {β : ℕ→Type} {g i N : ℕ} (C : Contest β g)

def accepts (i : ℕ) (Z : Gaps (β i) g) (M : Mask g) :=
  ∃ U x a, Labels.Deletes Z a x U ∧ C.select i M U x
def policy (N : ℕ) : Policy β (Fin g) := ⟨Finset.range N,C.check,C.accepts⟩
def lead (N : ℕ) (Z : Data β (Fin g)) := winner (C.policy N).test Z (List.range N)
def mask (N i : ℕ) (Z : Data β (Fin g)) := (C.policy N).chosen Z i (behind N i)

def Claim (N i : ℕ) (M : Mask g) (X : Data β (Fin g)) :=
  i<N ∧ ∃ Z, C.lead N Z=some i ∧ C.mask N i Z=M ∧
    (∀ j, j≠i → Z j=X j) ∧ (C.policy N).fixed Z i=population (X i)

variable {C} {X Y Z : Data β (Fin g)} {M : Mask g} {x : β i} {a : Fin g}

theorem Claim.shift (h : C.Claim N i M X) (d : ∀ j, j≠i → X j=Y j)
    (c : population (X i)=population (Y i)) : C.Claim N i M Y := by
  obtain ⟨l,V,s,t,w,e⟩ := h
  exact ⟨l,V,s,t,fun j m => (w j m).trans (d j m),e.trans c⟩

theorem Claim.pay (h : C.Claim N i M X)
    (el : Labels.Deletes (Z i) a x (X i)) (ok : C.select i M (X i) x)
    (apart : ∀ j, j≠i → Z j=X j)
    (uni : ∀ a b v, v∈Z i a → v∈Z i b → a=b) :
    C.lead N Z=some i ∧ C.mask N i Z=M := by
  obtain ⟨l,V,s,t,w,e⟩ := h
  have move : (C.policy N).Shift i V Z := by
    refine ⟨fun j m => (w j m).trans (apart _ m).symm,?_⟩
    rw [e]
    exact (Test.counts el (C.valid _ _ _ _ ok) uni).symm
  refine ⟨?_,(move.mask (high _ _)).symm.trans t⟩
  unfold lead at s ⊢
  rw [split_range l] at s ⊢
  apply Policy.priority move (fun _ y => List.mem_range.mp y) (high _ _) s
  exact ⟨_,_,_,el,by change C.select i (C.mask N i V) (X i) x; rwa [t]⟩

theorem claim_of_lead (w : C.lead N Z=some i) :
    i<N ∧ C.accepts i (Z i) (C.mask N i Z) := by
  have l : i<N := List.mem_range.mp (winner_mem w)
  unfold lead at w
  rw [split_range l] at w
  exact ⟨l,((wins_iff (by simp) (fun h => (high N i i h).false)).mp w).1⟩

end Contest
end
end Barrier.Lift

