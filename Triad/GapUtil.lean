import Triad.Inactive

/-! Local changes in the gap array. The order of anchors is arbitrary
but fixed. A general activity rule may use the entire vector of
qualification bits and the previously fixed panel allocation. -/
namespace Barrier.Gap
noncomputable section
open Finset
open scoped Classical

variable {α ι : Type*} [Fintype ι]

theorem isolate {f g : ι → ℕ} {i : ι}
    (off : ∀ j, j ≠ i → f j=g j)
    (eq : (∑ j, f j)%2=(∑ j, g j)%2) : f i%2=g i%2 := by
  have e : ∑ j ∈ univ.erase i, f j=∑ j ∈ univ.erase i, g j :=
    sum_congr rfl (fun _ h => off _ (mem_erase.mp h).1)
  rw [← sum_erase_add _ f (mem_univ i),← sum_erase_add _ g (mem_univ i),e] at eq
  omega

theorem monochrome {x y : Bool} (eq : x.toNat%2=y.toNat%2) : x=y := by
  cases x <;> cases y <;> first | rfl | contradiction

omit [Fintype ι] in
theorem separate_list {ord : List ι} (one : ord.Nodup) {i : ι} (occurs : i ∈ ord)
    {U V W : ι → List α} (u : ∀ j, j ≠ i → W j=U j) (v : ∀ j, j ≠ i → W j=V j) :
    ∃ s t, ord.flatMap W=s++W i++t ∧ ord.flatMap U=s++U i++t ∧ ord.flatMap V=s++V i++t := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem occurs
  obtain ⟨_,m,k⟩ := List.nodup_append.mp one
  have h := (List.nodup_cons.mp m).1
  have same (B : ι → List α) (e : ∀ j, j ≠ i → W j=B j) :
      (l++i::r).flatMap B=l.flatMap W++B i++r.flatMap W := by
    have left : l.flatMap W=l.flatMap B :=
      List.flatMap_congr (fun a ha => e a (k a ha i List.mem_cons_self))
    have right : r.flatMap W=r.flatMap B :=
      List.flatMap_congr (fun a ha => e a (fun s => h (s ▸ ha)))
    simp [List.flatMap_append,left,right]
  exact ⟨_,_,same W (fun _ _ => rfl),same U u,same V v⟩

structure Rule (α ι : Type*) where
  lab : Labels α
  digit : ι → α → Hue
  order : List ι
  all : ∀ i, i ∈ order
  once : order.Nodup
  test : ι → List α → Bool
  select : (ι → Bool) → ι → Bool
  qualified : ∀ i w, test i w=true → ∃ a b, w=[a,b] ∧ digit i a ≠ digit i b
  real : ∀ g i, select g i=true → g i=true

structure Value where
  residue : ℤ
  parity : ℕ
  active : ℕ
  numbers : Hue → ℕ
  weights : Hue → ℕ

namespace Rule
variable (Q : Rule α ι) (U : ι → List α)

def flags (i : ι) := Q.test i (U i)
def live := Q.select (Q.flags U)
def sums (fn : (α → Hue) → Hue → List α → ℕ) (c : Hue) (i : ι) :=
  if Q.live U i then 0 else fn (Q.digit i) c (U i)

def value (x : α) : Value where
  residue := Q.lab.check Q.digit U
  parity := Q.lab.sign x (Q.order.flatMap U)
  active := (∑ j, (Q.flags U j).toNat)%2
  numbers c := (∑ j, Q.sums U count c j)%2
  weights c := (∑ j, Q.sums U positions c j)%2

variable {Q U} {V : ι → List α} {i : ι} {x y : α}

theorem equals (off : ∀ j, j ≠ i → U j=V j)
    (eq : Q.value U x=Q.value V y) : Q.flags U=Q.flags V := by
  have e (j : ι) (h : j ≠ i) : Q.flags U j=Q.flags V j := by simp only [flags,off _ h]
  funext j
  by_cases same : j=i
  · subst j
    have h : (∑ j, (Q.flags U j).toNat)%2=(∑ j, (Q.flags V j).toNat)%2 :=
      congrArg Value.active eq
    exact monochrome (isolate (i:=i) (fun j l => congrArg Bool.toNat (e j l)) h)
  exact e j same

theorem inactive_sum (Q : Rule α ι) (off : ∀ j, j ≠ i → U j=V j) (e : Q.live U=Q.live V)
    (zero : Q.live U i=false) (fn : (α → Hue) → Hue → List α → ℕ) (c : Hue)
    (same : (∑ j, Q.sums U fn c j)%2=(∑ j, Q.sums V fn c j)%2) :
    fn (Q.digit i) c (U i)%2=fn (Q.digit i) c (V i)%2 := by
  have h := isolate (i:=i) (fun j l => by simp only [sums,e,off _ l]) same
  simpa only [sums,← e,zero,Bool.false_eq_true,ite_false] using h

omit [Fintype ι] in
theorem active_pair (Q : Rule α ι) (e : Q.live U i=true) :
    ∃ a b, U i=[a,b] ∧ Q.digit i a≠Q.digit i b :=
  Q.qualified _ _ (Q.real _ _ e)

end Rule
end
end Barrier.Gap

