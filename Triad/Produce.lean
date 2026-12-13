import Triad.AdvanceBadge

/-! Use precisely the journeys with the prescribed free variables.
Each determines the board, display and selected gap at every
index. The clock lower bound is needed only once per sweep. -/
namespace Barrier.Lift
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail Triad Circle
open scoped Classical

namespace Mount
variable {α U : Type} {g s t i j h k : ℕ} {D : Mount U g s t}
  {tag : α → Triad.Tag s} {f : Flags g} {M : Mask g}
  {J Q : D.Hike tag f M} {z : Box} {u : U} {l : Site s t} {b a : Fin g}
variable {Z : Type} [AddCommGroup Z] [Module Digit Z]
  {A : Stock D.K D.c} {E : Encoder Z} {B : D.Book A E}

def film (E : Encoder Z) (J : D.Hike tag f M) : Film α U Z g s t :=
  ⟨J.size,site J,fun i => (J.board i).val,fun i => E.write (J.cut i)⟩

def library (D : Mount U g s t) (A : Stock D.K D.c) (E : Encoder Z)
    (tag : α → Triad.Tag s) (f : Flags g) (M : Mask g) (T : Film α U Z g s t) :=
  ∃ J : D.Hike tag f M, J.start.free∈A.free ∧ T=film E J

namespace Book
variable (B : D.Book A E)

def studio (tag : α → Triad.Tag s) (L : Gap.Labels α) : Studio α U Z g s t :=
  ⟨D.P,tag,L,B.inc,D.library A E tag,D.c.A^D.c.k,E.clock⟩

theorem main (r : J.start.free∈A.free) (p : J.Hit i h l) :
    E.write (J.cut (i+1))=E.write (J.cut i)+B.inc ((J.f i).box h) (J.request i h) := by
  rw [request p]
  exact B.tree _ _ _ _ _ (J.good A r D.root (p.time.le.trans J.length_bound.le))
    (J.good A r D.root (Nat.le_trans p.time J.length_bound.le)) (transfer p)

theorem end_ (r : J.start.free∈A.free)
    (p : (D.setup tag f M).Step i l (J.endgame i) (J.endgame (i+1))) :
    E.write (J.cut (J.n+1+i+1))=E.write (J.cut (J.n+1+i))+
      B.inc (D.c.box i) ((D.setup tag f M).sectionAt i (J.endgame i)) := by
  rw [Nat.add_assoc (J.n+1),J.final_jobs,J.final_jobs,requestEnd]
  exact B.finish _ _ _ _ (J.extra_good A r D.root p.valid.le) (J.extra_good A r D.root p.valid)
    (transferEnd (J:=J) p)

theorem motion (r : J.start.free∈A.free) : (film E J).Motion D.P tag B.inc f M := by
  refine ⟨J.long,fun _ _ p q => ordered (J:=J) p q,fun i _ => (J.board i).property,?_,?_⟩
  · intro i e
    obtain ⟨_,_,_,_,t,_⟩ := moved (J:=J) e
    exact t
  intro i e
  obtain ⟨z,u,l,b,_,t⟩ := moved (J:=J) e
  refine ⟨z,u,l,b,t,?_⟩
  rcases Rig.Journey.parts (J:=J) e with w|⟨k,w,rfl⟩
  · obtain ⟨h,m,p⟩ := J.find w
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (b.owned (site_hit p)) |>.imp_right Prod.mk.inj
    exact B.main r p
  obtain ⟨m,p⟩ := J.step _ w
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (b.owned (site_end (J:=J) p)) |>.imp_right Prod.mk.inj
  exact B.end_ r p

include B in
theorem count (r : J.start.free∈A.free) :
    E.clock (E.write (J.cut 0))<D.c.A^D.c.k ∧ E.clock (E.write (J.cut J.size))=
      (E.clock (E.write (J.cut 0))+1)%(D.c.A^D.c.k) := by
  rw [B.clock _ (J.good A r D.root (Nat.zero_le _)),B.clock _ (J.good A r D.root le_rfl)]
  rw [J.first D.tree,J.last D.root]
  have l : J.start.clock<D.c.A^D.c.k := (A.mem.mp r).2.2.1
  exact ⟨l,J.sweep.tick l⟩

end Book
end Mount
end
end Barrier.Lift

