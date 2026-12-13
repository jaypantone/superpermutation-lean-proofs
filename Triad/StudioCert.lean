import Triad.Produce

/-! Derive all comparisons of displayed sequences from the
local encoding rules. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}
variable {Z : Type} [AddCommGroup Z] [Module Digit Z]
  {A : Stock D.K D.c} {E : Encoder Z}

omit [AddCommGroup Z] [Module Digit Z] in
theorem coincide (e : J.start=Q.start) : (film E J).Agree (film E Q) :=
  ⟨(Rig.Journey.equal e).2.1,fun _ l => same e l,
    fun i l => congrArg Subtype.val ((Rig.Journey.equal e).2.2 i l)⟩

omit [AddCommGroup Z] [Module Digit Z] in
theorem predecessor (w : (film E J).Before (D.library A E tag f M) i a) : prev J i a := by
  rcases w with b|⟨e,_,⟨Q,_,rfl⟩,d⟩
  · exact .inl b
  exact .inr ⟨e,Q,d⟩

omit [AddCommGroup Z] [Module Digit Z] in
theorem successor (w : (film E J).After (D.library A E tag f M) i a) : next J i a := by
  rcases w with b|⟨e,_,⟨Q,_,rfl⟩,d⟩
  · exact .inl b
  exact .inr ⟨e,Q,d⟩

namespace Book
variable (B : D.Book A E)
include B

theorem identify (tag : α → Triad.Tag s) (f : Flags g) (M : Mask g) :
    Film.Identifies (D.library A E tag f M) := by
  rintro _ _ ⟨J,p,rfl⟩ ⟨Q,q,rfl⟩ i j l m e
  have w := B.read _ _ (J.good A p D.root l) (Q.good A q D.root m) e.display
  have lights := congrArg Badge.light w
  rw [J.lights,Q.lights] at lights
  have boards : J.board i=Q.board j := by
    apply Subtype.ext
    have h : (J.board i).val.pair=(Q.board j).val.pair := e.pair
    have d : (J.board i).val.mobile=(Q.board j).val.mobile := e.mobile
    generalize (J.board i).val=x,(Q.board j).val=y at h d lights ⊢
    cases x;cases y;congr
  exact (Rig.Journey.identify D.root l m w boards).imp_left (fun u => ⟨u.1,coincide u.2⟩)

theorem no_meet (tag : α → Triad.Tag s) (f : Flags g) (M : Mask g) :
    Film.NoMeet D.P B.inc f (D.library A E tag f M) := by
  rintro _ _ ⟨J,p,rfl⟩ ⟨Q,q,rfl⟩ i j a b e r pa pb z u l x d w h
  have v := B.shift _ _ _ _ _ d _ _ (J.good A p D.root e.le) (Q.good A q D.root r) h
  exact reject v e r (predecessor pa) (successor pb) d w

theorem cert (tag : α → Triad.Tag s) (L : Gap.Labels α) (n : k^6≤D.c.A^D.c.k) :
    (B.studio tag L).Cert k where
  motion := by
    rintro f M _ ⟨J,d,rfl⟩
    exact B.motion d
  count := by
    rintro f M _ ⟨J,d,rfl⟩
    exact ⟨n,Nat.pow_pos D.c.pos,B.count d⟩
  identify := B.identify tag
  wrap := by
    rintro f M _ _ ⟨J,_,rfl⟩ ⟨Q,_,rfl⟩
    exact wrap J Q
  separate := B.no_meet tag

end Book
end Mount
end
end Barrier.Lift

