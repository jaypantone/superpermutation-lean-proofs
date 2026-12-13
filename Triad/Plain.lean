import Triad.Floor

/-! Ordinary board turns at the extra boxes of the root. No path
light is changed. They have a unique inverse in their section and
satisfy the same chronological restriction. -/
namespace Barrier
noncomputable section
open Timeline.Job Marker Triad

namespace Stack

def dmy : Lamp := ⟨0,fun _ => 0⟩
variable {α U : Type*} {s t : ℕ} (x : Stack α U s t) (z : Box) (u : U) (i : Site s t)

def plain := {x.turn z u dmy i with light := x.light}
def restore := {x.undo z u dmy i with light := x.light}

@[simp] theorem board_plain : (x.plain z u i).board z u=(x.board z u).spin i :=
  x.board_turn z u dmy i

@[simp] theorem board_restore : (x.restore z u i).board z u=(x.board z u).unspin i :=
  x.board_undo z u dmy i

@[simp] theorem plain_restore : (x.plain z u i).restore z u i = x := by
  simp [plain,restore,turn,undo]

@[simp] theorem restore_plain : (x.restore z u i).plain z u i=x := by
  simp [plain,restore,turn,undo]

end Stack

namespace Kit
variable {α U D : Type*} {s t : ℕ} (P : Kit α U D s t)

structure Plain (z : Box) (u : U) (i : Site s t) (x y : P.State) : Prop where
  live : (u,i) ∈ (P.tray z).sites
  action : y.val=x.val.plain z u i

structure Turn (z : Box) (u : U) (i : Site s t) (x y : P.State) : Prop where
  emits : emit P.tag ((P.tray z).enabled u) (x.val.board z u) i
  action : y.val=x.val.plain z u i

variable {P} {z w : Box} {u : U} {i j : Site s t} {x y v : P.State}

theorem Turn.plain (a : Turn P z u i x y) : Plain P z u i x y :=
  ⟨(P.tray _).full _ _ a.emits.live _,a.action⟩

theorem Turn.back (a : Turn P z u i x y) :
    takeIn P.tag ((P.tray z).enabled u) (y.val.board z u) i ∧
    x.val=y.val.restore z u i := by
  rw [a.action,Stack.plain_restore,Stack.board_plain]
  exact ⟨(emit.spin (x.property _ _) a.emits).2,rfl⟩

theorem Turn.forward (a : Turn P z u i x y) (b : Turn P z u j x v) : i=j ∧ y=v := by
  have e := emit.unique a.emits b.emits
  exact ⟨e,Subtype.ext (by rw [a.action,b.action,e])⟩

theorem Turn.reverse (a : Turn P z u i x y) (b : Turn P z u j v y) : i=j ∧ x=v := by
  have e := takeIn.unique a.back.1 b.back.1
  exact ⟨e,Subtype.ext (by rw [a.back.2,b.back.2,e])⟩

theorem turn_exists (al : (P.tray z).allowed u) (h : 1≤P.grade x z) :
    (∃ y i, Turn P z u i x y) ∧ (∃ v i, Turn P z u i v x) := by
  obtain ⟨a,b⟩ := (P.tray z).usable (x.val.paint P.tag z) u (P.tag x.val.mobile) al h
  obtain ⟨i,k⟩ := (emits_iff (B:=x.val.board z u) (tag:=P.tag) (A:=(P.tray z).enabled u)).mpr a
  obtain ⟨j,l⟩ := (takes_iff (B:=x.val.board z u) (tag:=P.tag) (A:=(P.tray z).enabled u)).mpr b
  constructor
  · have r := Stack.valid_turn x.property (emit.spin (x.property _ _) k).1 Stack.dmy
    exact ⟨⟨x.val.plain z u i,r⟩,i,k,rfl⟩
  have p := takeIn.undo (x.property _ _) l
  have r := Stack.valid_undo x.property p.1 Stack.dmy
  refine ⟨⟨x.val.restore z u j,r⟩,j,?_,?_⟩
  · exact (x.val.board_restore z u j).symm ▸ p.2
  exact (x.val.restore_plain _ _ _).symm

theorem Plain.unlit (a : Plain P z u i x y) : y.val.light=x.val.light := by
  rw [a.action]
  rfl

theorem Plain.ready (a : Plain P z u i x y) :
    ((x.val.board z u).spin i).Ready P.tag := by
  have d := y.property z u
  rwa [a.action,Stack.board_plain] at d

theorem Plain.elsewhere (a : Plain P z u i x y) (h : w≠z) :
    P.grade x w=P.grade y w ∧ P.mass x w=P.mass y w := by
  have e : x.val.pair w=y.val.pair w := by
    rw [a.action]
    exact (x.val.off_turn z u Stack.dmy i h).symm
  simp only [grade,mass,Stack.paint_eq _ _ _ e,and_self]

theorem Plain.change (a : Plain P z u i x y) :
    P.grade y z ≤ P.grade x z+1 ∧ P.grade x z ≤ P.grade y z+1 ∧
      P.mass y z=P.mass x z+1 := by
  apply Panel.change a.live
  · intro k ne
    rw [a.action]
    exact x.val.off_paint _ _ _ Stack.dmy ne
  change (y.val.board z u).digit P.tag i=up ((x.val.board z u).digit P.tag i)
  rw [a.action,Stack.board_plain]
  exact (Board.preconditions (x.property _ _) a.ready).2.2.2

end Kit
end
end Barrier

