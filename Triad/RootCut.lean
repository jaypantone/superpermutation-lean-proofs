import Triad.ViaWalks
import Triad.GapPair
import Triad.Arcs

/-! Work with the cut just before a distinguished anchor. The mobile
letter may be inserted after any stationary symbol numbered 1 to m. -/
namespace Barrier.Lift
open Assemble
variable {α : Type} {a x t : α} {u v D E : List α} {i j : ℕ}

def rooted (a : α) (w : List α) := ∃ u, w=a::u
def ready (D : List α) (x : α) := (x::D).Nodup
def base (D : List α) (x : α) (i : ℕ) := D.rotate i++[x]
def put (D : List α) (x : α) (i : ℕ) := D.take i++x::D.drop i

theorem rooted.cons (a : α) (w : List α) : rooted a (a::w) := ⟨w,rfl⟩

theorem rooted.append (h : rooted a u) (v : List α) : rooted a (u++v) := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨_,rfl⟩

theorem rooted.start (h : rooted a (u++v)) (ne : u≠[]) : rooted a u := by
  obtain ⟨s,p⟩ := h
  cases u with
  | nil => contradiction
  | cons y w => exact ⟨w,by rw [(List.cons.inj p).1]⟩

theorem rooted.put (h : rooted a D) (i : ℕ) (p : 0 < i) (x : α) :
    rooted a (Lift.put D x i) := by
  obtain ⟨u,rfl⟩ := h
  cases i with
  | zero => contradiction
  | succ => exact ⟨_,rfl⟩

theorem rooted.eq (h : rooted a u) (p : rooted a v) (e : u.Nodup)
    (z : List.IsRotated u v) : u=v := by
  obtain ⟨b,rfl⟩ := h
  obtain ⟨c,rfl⟩ := p
  obtain ⟨n,t⟩ := z
  have pos : 0 < (a::b).length := by simp
  have l := Nat.mod_lt n pos
  rw [← List.rotate_mod] at t
  have y := List.head?_rotate l
  rw [t,List.head?_cons,List.getElem?_eq_getElem l] at y
  have q : (a::b).get ⟨0,pos⟩=(a::b).get ⟨_,l⟩ := Option.some.inj y
  have h0 : 0=n%(a::b).length := congrArg Fin.val (e.get_inj_iff.mp q)
  rwa [← h0,List.rotate_zero] at t

theorem put_perm (D : List α) (x : α) (i : ℕ) : (put D x i).Perm (x::D) :=
  List.perm_middle.trans (by rw [List.take_append_drop])

theorem put_rotate (t : i≤D.length) :
    List.IsRotated (put D x i) (base D x i) := by
  rw [put,base,List.rotate_eq_drop_append_take t]
  simpa using (List.isRotated_append (l:=D.take i++[x]) (l':=D.drop i))

theorem base_perm (D : List α) (x : α) (i : ℕ) : (base D x i).Perm (x::D) :=
  List.perm_append_comm.trans ((List.rotate_perm D i).cons _)

theorem same (l : i≤D.length) (h : ready D x) (q : put D x i=put E x j)
    (r : j≤E.length) : D=E ∧ i=j := by
  obtain ⟨p,t⟩ := Gap.same_deletion q ((put_perm D x i).nodup_iff.mpr h)
  have u := congrArg List.length p
  rw [List.length_take,List.length_take,Nat.min_eq_left l,Nat.min_eq_left r] at u
  exact ⟨by rw [← D.take_append_drop i,p,t,List.take_append_drop],u⟩

theorem base_step (D : List α) (x : α) (i : ℕ) (h : D≠[]) :
    Passage.Step (base D x i) 0 (base D x (i+1)) := by
  rw [base,base,← List.rotate_rotate]
  have ne : D.rotate i≠[] := by simp [h]
  generalize D.rotate i=w at ne ⊢
  cases w with
  | nil => contradiction
  | cons a v => simpa using Passage.Step.slide a v x

end Barrier.Lift

