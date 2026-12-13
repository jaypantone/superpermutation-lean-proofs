import Triad.OneLap

/-! Two laps sharing a row have the same checkpoint, even if their
presentations start with different residents. -/
namespace Barrier.Lap
open Hooks
variable {α : Type} {a : List α} {p l : ℕ} {q r u v : Queue} {x y : U} {M N : Mark α}

def Ends (q : Queue) (y : U) := ∃ u d, q=u++[(d,y)]

theorem Ends.split (e : Ends (u++v) y) (n : v≠[]) : Ends v y := by
  obtain ⟨s,d,h⟩ := e
  cases v using List.reverseRecOn with
  | nil => contradiction
  | append_singleton v a =>
    rw [← List.append_assoc] at h
    exact ⟨v,d,by rw [(split_last h).2]⟩

theorem Ends.member (e : Ends q y) : y∈people q := by
  obtain ⟨s,d,rfl⟩ := e
  simp [people]

theorem ends_unique (a : Ends q y) (b : Ends r y) (e : (people q).Nodup)
    (rot : List.IsRotated q r) : q=r := by
  obtain ⟨i,h⟩ := rot
  rw [List.rotate_eq_drop_append_take_mod] at h
  generalize j : i%q.length=k at h
  obtain ⟨u,v,f,g⟩ : ∃ u v, q=u++v ∧ r=v++u :=
    ⟨q.take k,q.drop k,(q.take_append_drop k).symm,h.symm⟩
  subst q; subst r
  by_cases l : u=[]
  · simp [l]
  by_cases d : v=[]
  · simp [d]
  rw [people_sum] at e
  exact ((List.nodup_append.mp e).2.2 _ (b.split l).member _ (a.split d).member rfl).elim

theorem same_cut {g h : Queue} (z : (u++v).Nodup) (e : u++v=g++h)
    (k : v++u=h++g) (m : v≠[]) (n : h≠[]) : u=g := by
  have w : (u++v).rotate u.length=(u++v).rotate g.length := by
    rw [List.rotate_append_length_eq,e,List.rotate_append_length_eq,k]
  have r := z.rotate_congr (by simp [m]) _ _ w
  rw [Nat.mod_eq_of_lt (by simp [List.length_pos_iff.mpr m] : u.length < (u++v).length),
    Nat.mod_eq_of_lt (by rw [e];simp [List.length_pos_iff.mpr n] : g.length < (u++v).length)] at r
  exact (List.append_inj e r).1

theorem clash (h : Plan a.length x p q)
    (fixed : U → U) (e : Ends q (fixed x)) (d : Ends r (fixed y))
    (w : Offset a x p q [] M) (t : Offset a y l r [] N) (eq : M.id=N.id) :
    x=y ∧ q=r ∧ a.rotate p=a.rotate l := by
  obtain ⟨f,g,u,m,_,z⟩ := w
  obtain ⟨j,k,v,n,_,s⟩ := t
  have o := z.symm.trans (eq.trans s)
  simp only [key,List.append_nil,Id.mk.injEq] at o
  obtain ⟨rfl,o1,o2⟩ := o
  have cyc : List.IsRotated q r := by
    rw [u,v]
    suffices List.IsRotated (g++f) (j++k) from List.isRotated_append.trans this
    rw [o1]
    exact List.isRotated_append
  have w := ends_unique e d h.nodup cyc
  have nod := h.simple
  rw [u] at nod
  have same := same_cut nod (u.symm.trans (w.trans v)) o1 m n
  subst j
  rw [← List.rotate_rotate,← List.rotate_rotate] at o2
  exact ⟨rfl,w,List.rotate_injective _ o2⟩

theorem InLap.unique {i j : Move α} (b : Base a) (h : Plan a.length x p q)
    (fixed : U → U) (e : Ends q (fixed x)) (d : Ends r (fixed y))
    (w : InLap a x p q i) (t : InLap a y l r j) (eq : List.IsRotated i.1 j.1) :
    x=y ∧ q=r ∧ a.rotate p=a.rotate l := by
  obtain ⟨M,o,v⟩ := w
  obtain ⟨N,s,u⟩ := t
  exact clash h fixed e d o s (Mark.Appears.key b o.good s.good v u eq)

end Barrier.Lap

