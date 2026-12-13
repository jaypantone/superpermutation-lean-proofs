import Triad.LapSegment

/-! A plan has no dependence on the cuts within the old word.
Instantiate it at any offset of the right parity. -/
namespace Barrier.Lap
open Hooks

structure Plan (m : ℕ) (x : U) (p : ℕ) (q : Queue) : Prop where
  size : q.length=15
  gaps : roomy q
  mass : draw q+28=m
  avoid : x∉people q
  full : ∀ i, i=x ∨ i∈people q
  chosen : Picked x 0 p q

variable {α : Type} {a : List α} {m n p : ℕ} {x y : U} {q : Queue}

def key (a : List α) (x : U) (p : ℕ) (q : Queue) : Id α := ⟨x,q,a.rotate p⟩

def At (M : Mark α) (a : List α) (x : U) (p : ℕ) (q : Queue) :=
  M.Good a ∧ M.id=key a x p q

theorem Plan.advance (h : Plan m x p ((n,y)::q)) (d : m%4=0) :
    Plan m x (p+n+2) (q++[(n,y)]) := by
  have mass := h.mass
  have l := h.size
  have u : ∀ w, w∈q++[(n,y)] ↔ w ∈ (n,y)::q := by simp [or_comm]
  have v : ∀ w, w∈people (q++[(n,y)]) ↔ w∈people ((n,y)::q) := by simp [people,or_comm]
  refine ⟨?_,fun _ e => h.gaps _ ((u _).mp e),?_,mt (v _).mp h.avoid,
    fun i => (h.full i).imp_right (v _).mpr,?_⟩
  · simpa using l
  · rw [draw_cons] at mass
    rw [draw_sum,draw_cons]
    have e : draw []=0 := rfl
    omega
  have k : Picked x 0 p ([(n,y)]++q) := h.chosen
  apply (k.turn ?_).parity
  · simp [wt,draw]
  simp [wt]
  rw [draw_cons] at mass
  omega

theorem Plan.make (h : Plan a.length x p q) : ∃ M, At M a x p q := by
  have len := h.size
  obtain ⟨n,y,k,z,v,rfl⟩ : ∃ n y k z v, q=(n,y)::(k,z)::v := by
    cases q with
    | nil => contradiction
    | cons u q =>
      cases q with
      | nil => simp at len
      | cons w v => exact ⟨_,_,_,_,_,rfl⟩
  have h1 : 5≤n := h.gaps _ List.mem_cons_self
  have h2 : 5≤k := h.gaps _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have l : v.length=13 := by simp at len;omega
  have m := h.mass
  obtain ⟨r,u,w⟩ := decode ((n,y)::(k+2,z)::raise v) (a.rotate p) (by
    rw [draw_cons,draw_cons,draw_raise,List.length_rotate,l]
    rw [draw_cons,draw_cons] at m
    omega)
  obtain ⟨A,B,t,rfl⟩ : ∃ A B t, r=(A,y)::(B,z)::t := by
    cases r with
    | nil => contradiction
    | cons a r =>
      cases r with
      | nil => simp [shape] at u
      | cons b t =>
        cases a; cases b
        simp only [shape_cons,List.cons.injEq,Prod.mk.injEq] at u
        rw [u.1.2,u.2.1.2]
        exact ⟨_,_,_,rfl⟩
  simp only [shape_cons,List.cons.injEq,Prod.mk.injEq] at u
  have g : names t=people v := by rw [← people_shape,u.2.2,people_raise]
  let M := Mark.mk x y z A B t p
  have same : M.here=people ((n,y)::(k,z)::v) := by simp [M,Mark.here,Mark.pkt,g]
  refine ⟨M,⟨by change 5≤A.length;omega,by change 7≤B.length;omega,?_,?_,w,
    by rw [same];exact h.avoid,by rw [same];exact h.full,?_⟩,?_⟩
  · intro c e
    have q : (c.1.length,c.2)∈shape t := List.mem_map_of_mem (f:=fun z : Chunk α =>
      (z.1.length,z.2)) e
    rw [u.2.2] at q
    obtain ⟨d,_,s⟩ := List.mem_map.mp q
    have z := (Prod.mk.inj s).1
    omega
  · have y := congrArg List.length u.2.2
    simp only [shape_length,len_raise] at y
    change t.length=13
    omega
  · obtain ⟨f,s,d⟩ := h.chosen
    refine ⟨_,s,?_⟩
    simp only [M,Mark.pkt,shape_cons,u.1.1,u.2.1.1,u.2.2]
    exact ⟨d.1,ink_extra (q:=(k,z)::v) (by omega) d.2⟩
  change Id.mk _ _ (body ((A,y)::(B,z)::t))=_
  simp [M,key,w,u.1.1,u.2.1.1,u.2.2]

end Barrier.Lap

