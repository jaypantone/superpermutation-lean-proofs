import Triad.AffineView

/-! Use all sources and the final target as cuts. A film records
the boards and physical displays. A realization fills in missing
letters from a single fixed background. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Finset Timeline.Job
open scoped Classical

structure Film (α U Z : Type) (g s t : ℕ) where
  size : ℕ
  site : ℕ → Fin g
  board : ℕ → Stack (Extra α s) U s t
  screen : ℕ → Z

namespace Film
variable {α U Z : Type} {s t g i j n k : ℕ} {P : Plot U g s t}
  {f : Flags g} {a b : Fin g} {M : Mask g} {W V : Gaps α g}
  {tag : α → Triad.Tag s} {L : Labels α}
  {v y : Local α g} {D E : ℕ → Local α g}
  {J K : Film α U Z g s t}

def dart (J : Film α U Z g s t) (D : ℕ → Local α g) (i : ℕ) : Dart (Local α g) g :=
  ⟨D i,J.site i,D (i+1)⟩
def course (J : Film α U Z g s t) (D : ℕ → Local α g) : Course (Local α g) g :=
  ⟨D 0,(List.range J.size).map (J.dart D),D J.size⟩

theorem follows (J : Film α U Z g s t) (D : ℕ → Local α g) (n : ℕ) :
    Trail (D 0) ((List.range n).map (J.dart D)) (D n) := by
  induction n with
  | zero => exact .stay _
  | succ n ih =>
    rw [List.range_succ,List.map_append]
    exact ih.join (.step (J.dart D n) (.stay _))

theorem length (J : Film α U Z g s t) (D : ℕ → Local α g) :
    (J.course D).path.length=J.size := by simp [course]

theorem sorted (d : ∀ i j, i<j → j<J.size → J.site i<J.site j) : (J.course D).ordered := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp_of_mem (fun _ m l => d _ _ l (List.mem_range.mp m))

theorem lives (e : (J.course D).source v) : ∃ i, i<J.size ∧ D i=v := by
  simp only [Course.source,course,List.map_map,Function.comp_def,dart,List.mem_map,List.mem_range] at e
  exact e

theorem simple (q : ∀ i j, i<J.size → j<J.size → D i=D j → i=j) :
    (J.course D).simple := by
  simp only [Course.simple,course,List.map_map,Function.comp_def,dart]
  exact List.nodup_range.map_on (fun _ l _ r => q _ _ (List.mem_range.mp l) (List.mem_range.mp r))

theorem cut (lo : i≤J.size) : (J.course D).cut (D i) := by
  rcases Nat.eq_or_lt_of_le lo with e|l
  · exact .inl (congrArg D e)
  exact .inr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr l,rfl⟩,rfl⟩)

theorem fired (e : (J.course D).fired v a) : ∃ i, i<J.size ∧ D i=v ∧ J.site i=a := by
  obtain ⟨_,p,u,b⟩ := e
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp p
  exact ⟨j,List.mem_range.mp h,u,b⟩

theorem landed (e : (J.course D).landed v a) : ∃ i, i<J.size ∧ D (i+1)=v ∧ J.site i=a := by
  obtain ⟨_,p,u,b⟩ := e
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp p
  exact ⟨j,List.mem_range.mp h,u,b⟩

structure Same (J : Film α U Z g s t) (i : ℕ) (K : Film α U Z g s t) (j : ℕ) : Prop where
  display : J.screen i=K.screen j
  mobile : (J.board i).mobile=(K.board j).mobile
  pair : (J.board i).pair=(K.board j).pair

structure Agree (J K : Film α U Z g s t) : Prop where
  size : J.size=K.size
  site : ∀ i, i<J.size → J.site i=K.site i
  board : ∀ i, i≤J.size → J.board i=K.board i

theorem Agree.identical (d : J.Agree K) (w : ∀ i, i≤J.size → D i=E i) :
    J.course D=K.course E := by
  rw [course,course,←d.size,w J.size le_rfl,w 0 (Nat.zero_le _)]
  congr 1
  refine List.map_congr_left ?_
  intro i h
  have l := List.mem_range.mp h
  rw [dart,dart,d.site _ l,w _ l.le,w _ l]

end Film
end
end Barrier.Lift

