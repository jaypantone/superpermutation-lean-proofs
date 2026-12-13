import Triad.Unshift
import Triad.Routes

/-! A chronological trace of stationary rotations. A cut is one
of the sources of the turns or the final state. -/
namespace Barrier.Lift
open Paths
variable {S U : Type} {g : ℕ}

structure Dart (S : Type) (g : ℕ) where
  s : S
  k : Fin g
  t : S

def Dart.map (f : S → U) (d : Dart S g) : Dart U g := ⟨f d.s,d.k,f d.t⟩
abbrev Trace (S : Type) (g : ℕ) := List (Dart S g)
abbrev Trail {S : Type} {g : ℕ} := Follows (Dart.s (S:=S) (g:=g)) Dart.t

structure Course (S : Type) (g : ℕ) where
  s : S
  path : Trace S g
  t : S

namespace Course
def map (f : S → U) (C : Course S g) : Course U g :=
  ⟨f C.s,C.path.map (Dart.map f),f C.t⟩
def source (C : Course S g) (u : S) := u∈C.path.map Dart.s
def cut (C : Course S g) (u : S) := u=C.t ∨ C.source u
def fired (C : Course S g) (u : S) (k : Fin g) := ∃ d∈C.path, d.s=u ∧ d.k=k
def landed (C : Course S g) (u : S) (k : Fin g) := ∃ d∈C.path, d.t=u ∧ d.k=k
def ordered (C : Course S g) := C.path.Pairwise (fun d e => d.k<e.k)
def simple (C : Course S g) := (C.path.map Dart.s).Nodup

variable {C : Course S g} {u : S} {k : Fin g} (f : S → U)
theorem source.map (h : C.source u) : (C.map f).source (f u) := by
  obtain ⟨d,t,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem t,rfl⟩
theorem cut.map (h : C.cut u) : (C.map f).cut (f u) :=
  h.imp (congrArg f) (source.map f)
theorem fired.map (h : C.fired u k) : (C.map f).fired (f u) k := by
  obtain ⟨d,t,rfl,rfl⟩ := h
  exact ⟨_,List.mem_map_of_mem t,rfl,rfl⟩
theorem landed.map (h : C.landed u k) : (C.map f).landed (f u) k := by
  obtain ⟨d,t,rfl,rfl⟩ := h
  exact ⟨_,List.mem_map_of_mem t,rfl,rfl⟩

theorem ordered.down (h : (C.map f).ordered) : C.ordered := by
  unfold ordered Course.map at h
  rw [List.pairwise_map] at h
  exact h
theorem simple.down (h : (C.map f).simple) : C.simple := by
  have p : (C.path.map Dart.s).map f=((C.map f).path.map Dart.s) := by
    rw [map,List.map_map,List.map_map];rfl
  exact List.Nodup.of_map f (by rwa [p])

end Course

namespace Trail
variable {s t u : S} {A : Trace S g}
theorem map (f : S→U) (p : Trail s A t) :
    Trail (f s) (A.map (Dart.map f)) (f t) := by
  induction p with
  | stay => exact .stay _
  | step d _ ih => exact .step (d.map f) ih

theorem next (p : Trail s A t) {d} (e : d∈A) : d.t=t ∨ d.t∈A.map Dart.s := by
  induction p with
  | stay => contradiction
  | @step a B y h ih =>
    rcases List.mem_cons.mp e with rfl|w
    · by_cases k : B=[]
      · subst B; exact Or.inl h.empty
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr (h.first k)))
    exact (ih w).imp_right (List.mem_cons_of_mem _)

theorem prev (p : Trail s A t) {d} (e : d∈A) : d.s=s ∨ d.s∈A.map Dart.t := by
  induction p with
  | stay => contradiction
  | step a h ih =>
    rcases List.mem_cons.mp e with rfl|w
    · exact Or.inl rfl
    exact Or.inr (List.mem_cons.mpr (ih w))

end Trail
end Barrier.Lift

