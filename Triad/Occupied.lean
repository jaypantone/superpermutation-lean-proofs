import Triad.GapRead

/-! A gap with exactly two residents. The other three lists contain
only outside letters, and are preserved in a stationary step. -/
namespace Barrier.Lift
variable {α : Type} {g : ℕ}
structure Pair (α : Type) where
  p : List α
  a : α
  r : List α
  b : α
  q : List α

variable {I J : α → Bool} {x a b : α} {s t u v : List α} {l : Pair α}
  {A : Plan α g} {W : Gaps α g} {i : Fin g}

def project (I : α → Bool) (W : Gaps α g) : Gaps α g := fun k => (W k).filter I
def apart (I J : α → Bool) := ∀ x, I x=true → J x=false

theorem split_filter (h : s.filter I=a::t) :
    ∃ p u, s=p++a::u ∧ p.filter I=[] ∧ I a=true ∧ u.filter I=t := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    by_cases e : I y=true
    · rw [List.filter_cons_of_pos e] at h
      obtain ⟨rfl,z⟩ := List.cons.inj h
      exact ⟨[],s,rfl,rfl,e,z⟩
    rw [List.filter_cons_of_neg e] at h
    obtain ⟨p,u,l,f,k,c⟩ := ih h
    exact ⟨y::p,u,by rw [l];rfl,by rw [List.filter_cons_of_neg e,f],k,c⟩

theorem projection_edit (I : α → Bool) (W : Gaps α g) (i : Fin g) (L : List α) :
    project I (Function.update W i L)=Function.update (project I W) i (L.filter I) := by
  funext j
  by_cases e : j=i <;> simp [project,e]

namespace Pair

def text (l : Pair α) := frame l.p l.a l.r l.b l.q
def rotate (l : Pair α) (x : α) : Pair α := ⟨l.p,l.b,l.r,x,l.q⟩
def d (l : Pair α) := first l.p
def e (l : Pair α) := second l.p l.r

structure Fits (l : Pair α) (I : α → Bool) (u : List α) : Prop where
  eq : u=l.text
  p : l.p.filter I=[]
  r : l.r.filter I=[]
  q : l.q.filter I=[]
  a : I l.a=true
  b : I l.b=true

theorem choose (h : s.filter I=[a,b]) : ∃ l : Pair α, l.Fits I s ∧ l.a=a ∧ l.b=b := by
  obtain ⟨P,U,h,p,t,z⟩ := split_filter h
  obtain ⟨R,Q,e,r,m,q⟩ := split_filter z
  exact ⟨⟨P,a,R,b,Q⟩,⟨by rw [h,e];rfl,p,r,q,t,m⟩,rfl,rfl⟩

theorem Fits.project (h : l.Fits I s) : s.filter I=[l.a,l.b] := by
  simp [h.eq,text,frame,h.p,h.a,h.b,h.q,h.r]

theorem Fits.next (h : l.Fits I s) (u : I x=true) :
    (l.rotate x).Fits I (l.rotate x).text := ⟨rfl,h.p,h.r,h.q,h.b,u⟩

theorem Fits.outside (h : l.Fits I s) (u : I x=true) (d : apart I J) :
    (l.rotate x).text.filter J=s.filter J := by
  simp [rotate,text,h.eq,frame,d _ h.a,d _ h.b,d x u]

theorem Fits.order (h : l.Fits I s) : 0<l.d ∧ l.d<l.e ∧ l.e≤s.length := by
  simp only [d,e,first,second,h.eq,text,frame,List.length_append,List.length_cons]
  omega

theorem Fits.ext {k : Pair α} (h : l.Fits I s) (t : k.Fits I s) (p : s.Nodup) : l=k := by
  have e := h.project.symm.trans t.project
  simp only [List.cons.injEq,and_true] at e
  rw [h.eq] at p
  have eq := h.eq.symm.trans t.eq
  simp only [text,frame,e.1,e.2] at p eq
  obtain ⟨w,q⟩ := Gap.same_deletion eq p
  obtain ⟨y,z⟩ := Gap.same_deletion q (List.nodup_cons.mp p.of_append_right).2
  cases k;cases l
  simp only at w y z e
  congr <;> tauto

theorem Fits.shift (h : l.Fits I s) (x : α) :
    (l.rotate x).text.length=s.length := by
  simp [h.eq,text,frame,rotate]

theorem Fits.first_at (h : l.Fits I (W i)) (A : Plan α g) :
    AtGap A W i (offset A W i l.d) := inside _ _ _ (h.order.2.1.le.trans h.order.2.2)

theorem Fits.second_at (h : l.Fits I (W i)) (A : Plan α g) :
    AtGap A W i (offset A W i l.e) := inside _ _ _ h.order.2.2

end Pair
end Barrier.Lift

