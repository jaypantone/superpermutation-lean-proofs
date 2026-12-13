import Triad.TransportPoint

/-! Run the lift in reverse, including at the first point of
a particular physical realization of an interior cut. -/
namespace Barrier.Lift.Point
noncomputable section
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g}
  {k : Fin g} {M : Mask g}

theorem Step.back (h : Step F i P k Q) (b : Q.Live F R a o i M) :
    P.Live F R a o i M := by
  obtain ⟨_,u,v⟩ := h.three
  exact v.live (u.live b)

theorem Step.inverse (n : a.Nodup) (b : Q.Sound F a o i)
    (h : Step F i P k Q) (r : Step F i D k Q) : P=D := by
  obtain ⟨_,u,v⟩ := h.three
  obtain ⟨_,w,t⟩ := r.three
  obtain rfl := u.unique n b w
  exact v.unique n (u.sound b) t

theorem Live.lift {v : Local (β i) g} (h : P.Live F R a o i M) (u : Rot (P.scan F i) k v) :
    ∃ Q, Step F i P k Q ∧ Q.scan F i=v ∧ Q.Live F R a o i M := by
  obtain ⟨_,s,e⟩ := h.toSound.lift u
  exact ⟨_,s,e,s.live h⟩

theorem Live.reverse {v : Local (β i) g} (n : a.Nodup) (h : Q.Live F R a o i M)
    (u : Rot v k (Q.scan F i)) :
    ∃ P, Step F i P k Q ∧ P.scan F i=v ∧ P.Live F R a o i M := by
  obtain ⟨w,p,q⟩ := u.three
  obtain ⟨D,s,rfl,d⟩ := h.lift p
  obtain ⟨P,t,rfl,b⟩ := d.lift q
  obtain ⟨_,z,f⟩ := s.three
  obtain rfl := z.unique n d.toSound t
  exact ⟨_,f,rfl,b⟩

end
end Barrier.Lift.Point

