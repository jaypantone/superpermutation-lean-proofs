import Triad.Plain

/-! Disjoint visits in a single-box job, including a putative
rotation at a blocked active site. -/
namespace Barrier.Kit
noncomputable section
open Timeline.Job Circle Triad
variable {α U D : Type*} {s t : ℕ} {P : Kit α U D s t}
  {z : Box} {u : U} {i j l : Site s t} {x y v w : P.State}

def bankAt (P : Kit α U D s t) (z : Box) (u : U) (x : P.State) : Bank s t :=
  fun _ => readBoard P.tag ((P.tray z).enabled u) (x.val.board z u)

theorem Plain.transfer (a : Plain P z u i x y) :
    Transfer (P.bankAt z u x) (P.bankAt z u y) 0 0 (coord i) := by
  refine ⟨fun _ _ e => by omega,?_,?_⟩
  · simp only [bankAt,a.action,Stack.board_plain]
    exact Board.jump_of_spin (x.property z u) a.ready
  intro k h
  simp only [bankAt,a.action,Stack.board_plain]
  exact common_mask (x.property z u) a.ready h

theorem Plain.separate (F : Floor U s t) (a : Plain P z u i x y)
    (out : Turn P z u j x w) (back : Turn P z u l v y)
    {ax by' : ℕ} (m : Meeting ax (F.spot z u j) (F.spot z u l) by' (F.spot z u i)) : False := by
  have p := (Board.preconditions (x.property z u) a.ready).1
  have c : AtSection (P.bankAt z u x) (P.bankAt z u y) 0 0 0 (coord j) (coord i) (coord l)
      (F.spot z u j) (F.spot z u i) (F.spot z u l) :=
    ⟨⟨0,a.transfer⟩, F.portion z u, F.sectionAt z u p,fun _ => F.sectionAt z u out.emits.1,
      fun _ => F.sectionAt z u back.back.1.1⟩
  obtain ⟨left,right⟩ := (placed_order c (by omega) (by omega)).forced m
  exact no_cross a.transfer ⟨le_rfl, out.emits.2, fun _ _ h => by omega⟩
    ⟨le_rfl,back.back.1.2,fun _ _ h => by omega⟩ left right

end
end Barrier.Kit

