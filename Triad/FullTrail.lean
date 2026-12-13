import Triad.Darts

/-! The lifted trace through a prescribed interleaving at a cut. -/
namespace Barrier.Lift
noncomputable section
open Paths
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g}
  {k : Fin g} {M : Mask g} {s t : Local (β i) g}
  {U : Trace (Local (β i) g) g} {A B : Trace (Point α g) g}
  {C : Course (Local (β i) g) g} {J H : Course (Point α g) g}

def Plain (U : Trace (Local α g) g) := ∀ d∈U, Rot d.s d.k d.t

structure Full (F : Fleet α β) (R : Relays β g) (a : List α) (o : α) (i : ℕ) (M : Mask g)
    (P : Point α g) (A : Trace (Point α g) g) (Q : Point α g) : Prop where
  trail : Trail P A Q
  start : P.Live F R a o i M
  runs : ∀ d∈A, Point.Step F i d.s d.k d.t

namespace Full

theorem nil (p : P.Live F R a o i M) : Full F R a o i M P [] P := ⟨.stay _,p,by simp⟩
theorem cons (p : Point.Step F i P k D) (h : Full F R a o i M D A Q) :
    Full F R a o i M P (⟨P,k,D⟩::A) Q :=
  ⟨Follows.step (s:=Dart.s) (t:=Dart.t) ⟨P,k,D⟩ h.trail,p.back h.start,List.forall_mem_cons.mpr ⟨p,h.runs⟩⟩

theorem part {d : Dart (Point α g) g} (h : Full F R a o i M P (d::A) Q) :
    d.s=P ∧ Point.Step F i d.s d.k d.t ∧ Full F R a o i M d.t A Q := by
  obtain ⟨w,b,r⟩ := h
  cases w with
  | step _ t =>
    obtain ⟨s,u⟩ := List.forall_mem_cons.mp r
    exact ⟨rfl,s,⟨t,s.live b,u⟩⟩

theorem stop (h : Full F R a o i M P A Q) : Q.Live F R a o i M := by
  induction A generalizing P with
  | nil => rw [←h.trail.empty];exact h.start
  | cons _ _ ih => exact ih h.part.2.2

theorem state (h : Full F R a o i M P A Q) {d} (w : d∈A) : d.s.Live F R a o i M := by
  induction A generalizing P with
  | nil => contradiction
  | cons e _ ih =>
    rcases List.mem_cons.mp w with rfl|p
    · rw [h.part.1];exact h.start
    exact ih h.part.2.2 p

theorem constant (h : Full F R a o i M P A Q) {d} (w : d∈A) :
    F.load i P.W=F.load i d.s.W := by
  induction A generalizing P with
  | nil => contradiction
  | cons e _ ih =>
    rw [←h.part.1]
    rcases List.mem_cons.mp w with rfl|p
    · rfl
    exact h.part.2.1.load.trans (ih h.part.2.2 p)

theorem plain (h : Full F R a o i M P A Q) :
    Plain (A.map (Dart.map (Point.scan F i))) := by
  intro d e
  obtain ⟨_,k,rfl⟩ := List.mem_map.mp e
  exact (h.runs _ k).rot

theorem extend (b : Trail s U t) (u : Plain U) (h : P.Live F R a o i M) (e : P.scan F i=s) :
    ∃ A Q, Full F R a o i M P A Q ∧ A.map (Dart.map (Point.scan F i))=U ∧ Q.scan F i=t := by
  induction b generalizing P with
  | stay => exact ⟨_,_,nil h,rfl,e⟩
  | step d _ ih =>
    obtain ⟨f,l⟩ := List.forall_mem_cons.mp u
    obtain ⟨D,w,m,v⟩ := h.lift (k:=d.k) (v:=d.t) (by rw [e];exact f)
    obtain ⟨A,Q,h,z,x⟩ := ih l v m
    exact ⟨_,_,h.cons w,by rw [List.map_cons,z];simp [Dart.map,e,m],x⟩

theorem through (n : a.Nodup) (b : Trail s U t) (u : Plain U)
    (h : D.Live F R a o i M) (e : D.scan F i=t ∨ D.scan F i∈U.map Dart.s) :
    ∃ P A Q, Full F R a o i M P A Q ∧ P.scan F i=s ∧ A.map (Dart.map (Point.scan F i))=U ∧
      Q.scan F i=t ∧ (D=Q ∨ D∈A.map Dart.s) := by
  induction b with
  | stay => exact ⟨_,_,_,nil h,by simpa using e,rfl,by simpa using e,Or.inl rfl⟩
  | @step d U t b ih =>
    obtain ⟨f,l⟩ := List.forall_mem_cons.mp u
    by_cases eq : D.scan F i=d.s
    · obtain ⟨A,Q,v,m,y⟩ := extend (.step d b) u h eq
      refine ⟨_,_,_,v,eq,m,y,Or.inr (List.mem_map.mpr (v.trail.first ?_))⟩
      rintro rfl; contradiction
    have q : D.scan F i=t ∨ D.scan F i∈U.map Dart.s :=
      e.imp_right (fun m => (List.mem_cons.mp m).resolve_left eq)
    obtain ⟨P,A,Q,v,p,z,y,r⟩ := ih l q
    obtain ⟨X,x,w,_⟩ := v.start.reverse n (k:=d.k) (v:=d.s) (by rw [p];exact f)
    refine ⟨_,_,_,v.cons x,w,?_,y,r.imp_right (List.mem_cons_of_mem _)⟩
    rw [List.map_cons,z];simp [Dart.map,w,p]

end Full
end
end Barrier.Lift

