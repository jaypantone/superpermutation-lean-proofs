import Triad.StudioJoin

/-! Projection preserves validity, including at a join. Thus it
suffices to check the marked comparison on virtual films only. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Circle
open scoped Classical

namespace Studio
variable {α U Z : Type} {s t g k i j : ℕ} [AddCommGroup Z] [Module Digit Z]
  {f : Flags g} {a b x y : Fin g} {M : Mask g} {W V : Gaps α g}
  {c : Z} {u v : Local α g} {D E : ℕ → Local α g}
  {J K : Film α U Z g s t} {S : Studio α U Z g s t}
  {C H : Course (Local α g) g}

namespace Cert
variable (h : S.Cert k)
include h

theorem crossing {l : Fin g} (p : (S.play c).across M u a b) (q : (S.play c).across M v x y)
    (r : Act S.rule u l v) (s₀ : Visits a.val b.val ⟨l.val,2⟩)
    (t₀ : Visits x.val y.val ⟨l.val,0⟩) : False := by
  obtain ⟨J,D,i,d,m,rfl,rfl,h₁⟩ := h.earlier p
  obtain ⟨K,E,j,e,n,rfl,rfl,h₂⟩ := h.later q
  obtain ⟨b,z,U,w,a,o,f⟩ := (d.cuts _ m.le).alternative (e.cuts _ n) r
  have h₃ := e.live
  unfold eligible at h₁ h₂ h₃
  rw [← b.flags] at h₂ h₃
  exact h.separate _ _ J K d.live h₃ _ _ _ _ m n h₁ h₂ _ _ _ _ a o f s₀ t₀

theorem correct (c : Z) : (S.play c).Valid S.rule k where
  active := by
    rintro M _ ⟨J,D,d,rfl⟩
    exact (d.moves h).active d.cuts
  sorted := by
    rintro M _ ⟨J,D,d,rfl⟩
    exact Film.sorted (d.moves h).ordered
  long := by
    rintro M _ ⟨J,D,d,rfl⟩
    rw [Film.length]
    exact (d.moves h).long
  simple := by
    rintro M _ ⟨J,D,d,rfl⟩
    exact Film.simple fun _ _ p q v => (d.source h d p q v).1
  history := by
    rintro M _ _ u ⟨J,D,d,rfl⟩ ⟨K,E,e,rfl⟩ p q
    obtain ⟨i,l,x⟩ := Film.lives p
    obtain ⟨j,m,y⟩ := Film.lives q
    exact (d.source h e l m (x.trans y.symm)).2.2
  inverse := by
    rintro M _ _ ⟨J,D,d,rfl⟩ ⟨K,E,e,rfl⟩ p
    have t := (d.moves h).long
    have u := (e.moves h).long
    rcases d.identify h e (le_refl J.size) (le_refl K.size) p with r|v|v
    · exact r.2.2
    · omega
    omega
  cycle := by
    rintro M _ ⟨J,D,d,rfl⟩
    have p := h.count _ _ _ d.live
    rw [(d.cuts 0 (Nat.zero_le _)).display,(d.cuts _ le_rfl).display] at p
    exact p
  separate _ _ _ _ := h.apart
  same _ _ _ _ _ _ p q := ⟨h.incoming p.1 q.1,h.outgoing p.2 q.2⟩
  crossing _ _ _ _ _ _ _ _ := h.crossing

theorem occurs (p : S.eligible W M J) (l : i≤J.size)
    (q : J.Lit S.P S.tag S.lab S.inc W c i v) : (S.play c).has M v := by
  obtain ⟨D,d,rfl⟩ := (h.motion _ _ _ p).runs l q
  exact ⟨_,⟨_,_,show_of p d,rfl⟩,Film.cut l⟩

theorem launches (p : S.eligible W M J)
    (q : J.Lit S.P S.tag S.lab S.inc W c 0 v) : (S.play c).initial M v := by
  obtain ⟨D,d,rfl⟩ := (h.motion _ _ _ p).runs (Nat.zero_le _) q
  exact ⟨_,⟨_,_,show_of p d,rfl⟩,rfl⟩

end Cert
end Studio
end
end Barrier.Lift

