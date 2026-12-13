import Triad.WalkRows
import Triad.Wheels

/-! Realize the formal fresh letters at an arbitrary set of sixteen
new symbols. Keep the inverse on all letters occurring in a contour. -/
namespace Barrier.Lap
open Hooks Assemble SuperpermutationUpperBound
variable {α : Type} {a xs d : List α} {s : α} {q : Packet α} {r : Move α} {p : ℕ}

structure Labeling (a xs : List α) where
  name : U → α
  one : Function.Injective name
  full : ∀ z, z∈xs ↔ ∃ i, name i=z
  plain : xs.Nodup
  out : ∀ i, name i∉a

theorem labeling (h : Fresh a s xs) (size : xs.length=16) : Nonempty (Labeling a xs) := by
  let e : U ≃ Fin xs.length := Fintype.equivOfCardEq (by rw [Fintype.card_fin,size,sixteen])
  obtain ⟨u,_,v⟩ := List.nodup_append.mp h.plain
  refine ⟨fun i => xs.get (e i),fun _ _ eq => e.injective (u.get_inj_iff.mp eq),?_,u,?_⟩
  · intro z
    rw [List.mem_iff_get]
    exact ⟨fun ⟨j,hj⟩ => ⟨e.symm j,by simpa using hj⟩,fun ⟨i,hi⟩ => ⟨_,hi⟩⟩
  exact fun _ y => v _ (List.get_mem ..) _ y rfl

theorem split_emit (q : Packet α) :
    (emit q).Perm ((names q).map tag ++ old (body q)) := by
  induction q with
  | nil => exact .nil
  | cons z q ih =>
    obtain ⟨b,x⟩ := z
    rw [emit_cons,names_cons,body_cons,old_sum,List.map_cons,List.cons_append]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    refine (ih.append_left (old b)).trans ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

namespace Labeling
variable (l : Labeling a xs)

def f : Letter α → α := Sum.elim id l.name
noncomputable def g [DecidableEq α] (z : α) : Letter α :=
  if z∈xs then tag (Function.invFun l.name z) else .inl z

theorem actual (h : On d p q) :
    ((emit q).map l.f).Perm (xs++body q) := by
  have pl := complete_unique _ (by rw [names_length,h.count]) h.complete
  have e : ((names q).map l.name).Perm xs := by
    apply (List.perm_ext_iff_of_nodup (pl.map l.one) l.plain).mpr
    intro z
    simp only [List.mem_map,l.full,h.complete,true_and]
  have k := (split_emit q).map l.f
  rw [List.map_append] at k
  exact k.trans (by simpa [old,f,tag,Function.comp_def] using e.append_right (body q))

theorem perm (h : d.Perm a) (m : Represents d r) :
    (r.1.map l.f).Perm (xs++a) := by
  obtain ⟨z,t,e,b⟩ := m
  refine ((b.perm.map l.f).symm.trans (l.actual e)).trans (List.Perm.append_left _ ?_)
  rw [e.old]
  exact (List.rotate_perm d t).trans h

variable [DecidableEq α]

theorem back (h : d.Perm a) (m : Represents d r) :
    (r.1.map l.f).map l.g=r.1 := by
  obtain ⟨z,t,e,b⟩ := m
  rw [List.map_map]
  refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
  intro y hy
  have a' := (split_emit z).mem_iff.mp (b.perm.mem_iff.mpr hy)
  rcases List.mem_append.mp a' with w|w
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp w
    have d := (l.full _).mpr ⟨i,rfl⟩
    change l.g (l.name i)=tag i
    rw [g,ite_eq_left_iff.mpr (by tauto),Function.leftInverse_invFun l.one i]
  obtain ⟨x,y,rfl⟩ := List.mem_map.mp w
  rw [e.old,List.mem_rotate] at y
  have ne : x∉xs := by
    intro hx
    obtain ⟨i,rfl⟩ := (l.full _).mp hx
    exact l.out i (h.mem_iff.mp y)
  change l.g x=.inl x
  simp [g,ne]

theorem forget (q : Packet α) :
    restrictTo a ((emit q).map l.f)=restrictTo a (body q) := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    obtain ⟨b,x⟩ := z
    simp only [emit_cons,body_cons,List.map_append,List.map_cons]
    unfold restrictTo at ih ⊢
    have e : (old b).map l.f=b := by simp [old,f,Function.comp_def]
    rw [e,List.filter_append,List.filter_append,List.filter_cons_of_neg (by
      change ¬decide (l.name x ∈ a)=true
      simpa using l.out x),ih]

theorem above (h : d.Perm a) (long : d≠[]) (m : Represents d r) :
    CyclicEq d (restrictTo a (r.1.map l.f)) := by
  obtain ⟨z,t,e,b⟩ := m
  have c : CyclicEq d (restrictTo a ((emit z).map l.f)) := by
    rw [l.forget,e.old,restrict_self ((List.rotate_perm d t).trans h),← rot_rotate]
    exact CyclicEq.of_rot long _
  have p : (emit z).map l.f≠[] := by
    intro eq
    have w := c.nonempty_right
    simp [eq,restrictTo] at w
  exact c.trans ((rotated_cyclic (b.map _) p).filter _ c.nonempty_right)

end Labeling
end Barrier.Lap

