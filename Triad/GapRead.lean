import Triad.GapSlot

namespace Barrier.Lift
variable {α : Type} {g : ℕ} {A B : Plan α g} {W Z : Gaps α g}
  {i j : Fin g} {u v : List α} {x : α} {m n : ℕ}

def Clean (G : α → Bool) (A : Plan α g) (W : Gaps α g) :=
  (∀ i, G (A i)=true) ∧ ∀ i, ∀ x∈W i, G x=false

variable {G : α → Bool}

theorem Clean.insert (h : Clean G A W) (p : G x=false)
    (d : W i=u++v) : Clean G A (Function.update W i (u++x::v)) := by
  refine ⟨h.1,?_⟩
  intro j y e
  by_cases t : j=i
  · subst j
    rw [Function.update_self,List.mem_append,List.mem_cons] at e
    rcases e with f|rfl|f
    · exact h.2 i y (by rw [d];exact List.mem_append_left _ f)
    · exact p
    exact h.2 i y (by rw [d];exact List.mem_append_right _ f)
  exact h.2 _ _ (by rw [Function.update_of_ne t] at e;exact e)

theorem Clean.cut (h : Clean G A W) {L : List (Fin g)} :
    L.flatMap (band A W)=[] ∨ ∃ y t, L.flatMap (band A W)=y::t ∧ G y=true := by
  cases L with
  | nil => exact .inl rfl
  | cons i L => exact .inr ⟨_,_,rfl,h.1 _⟩

theorem Clean.compare (h : Clean G A W) (z : Clean G B Z) {L : List (Fin g)}
    (e : L.flatMap (band A W)=L.flatMap (band B Z)) :
    ∀ i∈L, A i=B i ∧ W i=Z i := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨m,f⟩ := List.cons.inj e
    change W i++L.flatMap (band A W)=Z i++L.flatMap (band B Z) at f
    have k : W i=Z i ∧ L.flatMap (band A W)=L.flatMap (band B Z) := by
      rcases List.append_eq_append_iff.mp f with ⟨d,q,t⟩|⟨d,q,t⟩
      · cases d with
        | nil => exact ⟨by simpa using q.symm,t⟩
        | cons x d =>
          have a := z.2 i x (by rw [q];simp)
          rcases h.cut (L:=L) with l|⟨y,v,l,b⟩
          · simp [l] at t
          rw [t] at l
          rw [(List.cons.inj l).1,b] at a;contradiction
      cases d with
      | nil => exact ⟨by simpa using q,t.symm⟩
      | cons x d =>
        have a := h.2 i x (by rw [q];simp)
        rcases z.cut (L:=L) with l|⟨y,v,l,b⟩
        · simp [l] at t
        rw [t] at l
        rw [(List.cons.inj l).1,b] at a;contradiction
    intro j p
    rcases List.mem_cons.mp p with rfl|u
    · exact ⟨m,k.1⟩
    exact ih k.2 j u

theorem Clean.unique (h : Clean G A W) (z : Clean G B Z) (e : word A W=word B Z) :
    A=B ∧ W=Z := by
  have l (i : Fin g) := h.compare z e i (order_all i)
  exact ⟨funext fun i => (l i).1,funext fun i => (l i).2⟩

theorem rooted.all (p : rooted x (word A W)) (Z : Gaps α g) : rooted x (word A Z) := by
  unfold word at p ⊢
  obtain ⟨u,h⟩ := p
  cases L : order g with
  | nil => rw [L] at h;contradiction
  | cons i l =>
    rw [L] at h
    exact ⟨_,by simp only [List.flatMap_cons,band,List.cons_append];rw [(List.cons.inj h).1]⟩

end Barrier.Lift

