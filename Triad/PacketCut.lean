import Triad.Packets

/-! A rotation between two presentations cut just after fresh letters
must split along an actual chunk boundary. -/
namespace Barrier.Lap
open Hooks
variable {α : Type} {q r : Packet α} {p t : List (Letter α)}

theorem delimiter (q : Packet α) :
    emit q=[] ∨ ∃ w x, emit q=w++[tag x] := by
  induction q using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton q c _ =>
    obtain ⟨a,x⟩ := c
    exact Or.inr ⟨emit q++old a,x,by simp [emit]⟩

theorem left_ends (h : t++p=emit q) : p=[] ∨ ∃ w x, p=w++[tag x] := by
  induction p using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton p a _ =>
    rcases delimiter q with z|⟨w,x,e⟩
    · rw [z] at h; simp at h
    rw [e,← List.append_assoc] at h
    obtain ⟨_,eq⟩ := List.append_inj h (by have u := congrArg List.length h; simp only [List.length_append,List.length_singleton] at u ⊢;omega)
    exact Or.inr ⟨_,x,by rw [(List.cons.inj eq).1]⟩

theorem cut_tag {x : U} (e : emit q=p++tag x::t) :
    ∃ a b : Packet α, q=a++b ∧ emit a=p++[tag x] ∧ emit b=t := by
  induction q generalizing p with
  | nil => simp [emit] at e
  | cons c q ih =>
    obtain ⟨v,y⟩ := c
    rw [emit_cons] at e
    rcases List.append_eq_append_iff.mp e with ⟨w,h,g⟩|⟨w,h,g⟩
    · cases w with
      | nil =>
        obtain ⟨j,rfl⟩ := List.cons.inj g
        exact ⟨[(v,y)],q,rfl,by simp [emit,h,j],rfl⟩
      | cons z w =>
        obtain ⟨rfl,l⟩ := List.cons.inj g
        obtain ⟨a,b,rfl,u,d⟩ := ih l
        exact ⟨(v,y)::a,b,rfl,by rw [emit_cons,h,u];simp,d⟩
    cases w with
    | nil =>
      obtain ⟨j,rfl⟩ := List.cons.inj g
      exact ⟨[(v,y)],q,rfl,by simp [emit,h,j],rfl⟩
    | cons z w =>
      have j := (List.cons.inj g).1
      have u : tag x∈old v := by rw [h];simp [j]
      simp [old,tag] at u

theorem rotated (e : List.IsRotated (emit q) (emit r)) :
    ∃ a b : Packet α, q=a++b ∧ r=b++a := by
  obtain ⟨i,w⟩ := e
  rw [List.rotate_eq_drop_append_take_mod] at w
  generalize j : i%(emit q).length=k at w
  have t := (emit q).take_append_drop k
  rcases left_ends w with h|⟨p,x,h⟩
  · rw [h,List.append_nil] at w
    rw [h,List.nil_append,w] at t
    exact ⟨[],q,rfl,by rw [List.append_nil];exact emit_injective t⟩
  rw [h,List.append_assoc,List.singleton_append] at t
  obtain ⟨a,b,g,z,c⟩ := cut_tag t.symm
  exact ⟨a,b,g,emit_injective (by rw [emit_sum,z,c,← h]; exact w.symm)⟩

end Barrier.Lap

