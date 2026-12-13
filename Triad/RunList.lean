import Triad.Land

/-! Concatenate the trips of a sweep from any incoming site.
The last boundary of a nonempty trace is independent of its input. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}
variable {u v w : Port α} {l : Fin g} {E Y : Edge α g} {d : Dart (Point α g) g}
  {A : Trace (Point α g) g} {K : List (Trip α g)} {L : List (Edge α g)}

def Halt (F : Fleet α β) (i : ℕ) (A : Trace (Point α g) g) (Q : Point α g) (v : Port α) :=
  ∃ d, A.getLast?=some d ∧ d.t=Q ∧ Land F i Q d.k v

theorem Halt.unique (h : Halt F i A Q u) (r : Halt F i A Q v)
    (n : a.Nodup) (p : Q.Sound F a o i) : u=v := by
  obtain ⟨d,t,_,w⟩ := h
  obtain ⟨e,f,_,z⟩ := r
  obtain rfl := Option.some.inj (t.symm.trans f)
  exact w.unique n p z

theorem Halt.prepend (h : Halt F i A Q v) (d : Dart (Point α g) g) : Halt F i (d::A) Q v := by
  obtain ⟨e,m,t,p⟩ := h
  exact ⟨_,by rw [List.getLast?_cons,m];rfl,t,p⟩

structure RunList (F : Fleet α β) (R : Relays β g) (o : α) (i : ℕ) (M : Mask g)
    (A : Trace (Point α g) g) (Q : Point α g) (k : Fin g) (u : Port α)
    (K : List (Trip α g)) (v : Port α) : Prop where
  all : ∀ T∈K, Granted F R o T i M
  srcs : K.map Trip.point=A.map Dart.s
  exits : K.map Trip.j=A.map Dart.k
  start : ∃ T S, K=T::S ∧ T.i=k
  links : K.IsChain (fun T S => T.j=S.i)
  moves : Travel u K v
  last : Halt F i A Q v

namespace Catalogue.Kept

theorem sequence (b : B.Regular R a.length) (n : a.Nodup) (h : Kept F R a o B i M J)
    (w : Trail P A Q) (r : ∀ d∈A, d∈J.path) (p : Reached F B i M P k u) (s : A≠[]) :
    ∃ K v, RunList F R o i M A Q k u K v := by
  induction w generalizing k u with
  | stay => contradiction
  | @step d A Q f ih =>
    obtain ⟨e,t⟩ := List.forall_mem_cons.mp r
    obtain ⟨T,c,x,y,z,rfl,q⟩ := h.issue b n e p
    by_cases m : A=[]
    · subst A
      have g := f.empty
      subst Q
      exact ⟨[T],T.dst,⟨by simpa,by simp [x],by simp [z],⟨_,_,rfl,y⟩,by simp,
        .cons _ (.nil _),⟨d,rfl,rfl,q.land⟩⟩⟩
    obtain ⟨K,v,u⟩ := ih t q m
    refine ⟨T::K,v,⟨List.forall_mem_cons.mpr ⟨c,u.all⟩,by simp [x,u.srcs],
      by simp [z,u.exits],⟨_,_,rfl,y⟩,?_,.cons _ u.moves,u.last.prepend d⟩⟩
    obtain ⟨W,S,rfl,j⟩ := u.start
    exact List.isChain_cons_cons.mpr ⟨z.trans j.symm,u.links⟩

theorem last (b : B.Regular R a.length) (h : Kept F R a o B i M J) :
    ∃ v, Halt F i J.path J.t v := by
  have aux {P A Q} (w : Trail P A Q) (z : ∀ d∈A, d∈J.path) (m : A≠[]) :
      ∃ v, Halt F i A Q v := by
    induction w with
    | stay => contradiction
    | @step d A Q f ih =>
      obtain ⟨e,t⟩ := List.forall_mem_cons.mp z
      by_cases u : A=[]
      · subst A
        obtain ⟨v,l⟩ := (h.full.runs d e).land
        exact ⟨v,d,rfl,f.empty,by rw [←f.empty];exact l⟩
      obtain ⟨_,v⟩ := ih t u
      exact ⟨_,v.prepend d⟩
  exact aux h.full.trail (fun _ m => m) (by have := h.long b;rintro e;rw [e] at this;contradiction)

end Catalogue.Kept
end
end Barrier.Lift

