import Triad.FilmCompare

/-! Project the family of virtual executions with a fixed additive
constant. No labels of unrepresented pairs occur in the film choice. -/
namespace Barrier.Lift
noncomputable section
open Triad Gap Circle
open scoped Classical

structure Studio (α U Z : Type) (g s t : ℕ) where
  P : Plot U g s t
  tag : α → Tag s
  lab : Labels α
  inc : Timeline.Job.Box → U → Z
  allows : Flags g → Mask g → Film α U Z g s t → Prop
  period : ℕ
  clock : Z → ℕ

namespace Studio
variable {α U Z : Type} {s t g k i j : ℕ} [AddCommGroup Z] [Module Digit Z]
  {f : Flags g} {a b x y : Fin g} {M : Mask g} {W V : Gaps α g}
  {c : Z} {u v : Local α g} {D E : ℕ → Local α g}
  {J K : Film α U Z g s t} {S : Studio α U Z g s t}
  {C H : Course (Local α g) g}

def rule (S : Studio α U Z g s t) := S.P.rule S.tag S.lab
def eligible (S : Studio α U Z g s t) (W : Gaps α g) := S.allows (S.P.flags S.tag W)

structure Cert (S : Studio α U Z g s t) (k : ℕ) : Prop where
  motion : ∀ f M J, S.allows f M J → J.Motion S.P S.tag S.inc f M
  count : ∀ f M J, S.allows f M J → k^6≤S.period ∧ 0<S.period ∧
    S.clock (J.screen 0)<S.period ∧ S.clock (J.screen J.size)=(S.clock (J.screen 0)+1)%S.period
  identify : ∀ f M, Film.Identifies (S.allows f M)
  wrap : ∀ f M J K, S.allows f M J → S.allows f M K → J.site 0<K.site (K.size-1)
  separate : ∀ f M, Film.NoMeet S.P S.inc f (S.allows f M)

structure Show (S : Studio α U Z g s t) (M : Mask g) (c : Z) (J : Film α U Z g s t)
    (D : ℕ → Local α g) : Prop where
  live : S.eligible (D 0).W M J
  cuts : J.Realizes S.P S.tag S.lab S.inc (D 0).W c D

def play (S : Studio α U Z g s t) (c : Z) : Pilot α g where
  path M C := ∃ J D, S.Show M c J D ∧ C=J.course D
  period := S.period
  clock _ v := S.clock (c+S.P.total S.inc S.tag v.W)

theorem show_of (d : S.eligible W M J) (e : J.Realizes S.P S.tag S.lab S.inc W c D) :
    S.Show M c J D := by
  have b := (e 0 (Nat.zero_le _)).board.same
  refine ⟨?_,?_⟩
  · unfold eligible at *
    rwa [← b.flags]
  intro i h
  obtain ⟨⟨p,t⟩,u,r⟩ := e i h
  exact ⟨⟨b.symm.trans p,t⟩,u,r⟩

namespace Show
variable (d : S.Show M c J D)
include d

theorem moves (h : S.Cert k) : J.Motion S.P S.tag S.inc (S.P.flags S.tag (D 0).W) M :=
  h.motion _ _ _ d.live

theorem aligned (e : S.Show M c K E) (p : i≤J.size) (q : j≤K.size) (v : D i=E j) :
    S.eligible (D 0).W M K := by
  have m := ((d.cuts _ p).equal (e.cuts _ q) v).1.flags
  unfold eligible
  rw [m];exact e.live

theorem identify (h : S.Cert k) (e : S.Show M c K E)
    (p : i≤J.size) (q : j≤K.size) (v : D i=E j) :
    (i=j ∧ J.Agree K ∧ J.course D=K.course E) ∨ (i=0 ∧ j=K.size) ∨ (i=J.size ∧ j=0) := by
  obtain ⟨b,l⟩ := (d.cuts _ p).equal (e.cuts _ q) v
  have t := h.identify _ _ J K d.live (d.aligned e p q v) _ _ p q l
  exact t.imp_left fun w => ⟨w.1,w.2,w.2.all_eq d.cuts e.cuts b⟩

theorem source (h : S.Cert k) (e : S.Show M c K E)
    (p : i<J.size) (q : j<K.size) (v : D i=E j) :
    i=j ∧ J.Agree K ∧ J.course D=K.course E := by
  rcases d.identify h e p.le q.le v with t|w|w
  · exact t
  · omega
  omega

theorem target (h : S.Cert k) (e : S.Show M c K E)
    (p : i<J.size) (q : j<K.size) (v : D (i+1)=E (j+1)) :
    i=j ∧ J.Agree K ∧ J.course D=K.course E := by
  rcases d.identify h e p q v with t|w|w
  · exact ⟨Nat.succ.inj t.1,t.2⟩
  · omega
  omega

end Show
end Studio
end
end Barrier.Lift

