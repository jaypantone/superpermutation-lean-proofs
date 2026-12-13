import Triad.VisitFilm

/-! Uniqueness of the free data on an interior cut. One sees the path
in the display. To recover the starting time one also needs the board. -/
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
variable {L : Gap.Labels α} {v : Local α g} {leaves : Finset Branch} {leaf : Branch} {x : FreeData}

variable {J Q : D.Hike tag (D.P.flags tag v.W) M}

theorem Visit.size (p : Visit A v leaf x J i) : i≤J.size := p.valid.trans J.length_bound.le

theorem Visit.recover (p : Visit A v leaf x J i) :
    x=(J.start.time,J.start.B,J.start.clock,(J.cut i).light,(J.cut i).log.view (J.cut i).time) := by
  rw [J.file p.valid D.root,J.lights,J.tree_at p.valid]
  exact p.values.symm

theorem Visit.decode {m : Branch} {y : FreeData} (p : Visit A v leaf x J i) (q : Visit A v m y Q j)
    (e : J.cut i=Q.cut j) : (leaf,x)=(m,y) := by
  have t := congrArg Badge.light e
  rw [J.lights,Q.lights] at t
  have d : J.board i=Q.board j := by
    apply Subtype.ext
    exact p.raw.trans ((congrArg (D.P.data tag v) t).trans q.raw.symm)
  rcases Rig.Journey.identify D.root p.size q.size e d with ⟨_,b⟩|⟨u,_⟩|⟨_,u⟩
  · rw [←p.path,←q.path,p.recover,q.recover,e,b]
  · exact (p.pos.ne' u).elim
  exact (q.pos.ne' u).elim

def witness (A : Stock D.K D.c) (E : Encoder Z) (tag : α → Triad.Tag s) (v : Local α g)
    (M : Mask g) (p : Branch × FreeData) (z : Z) :=
  ∃ (J : D.Hike tag (D.P.flags tag v.W) M) (i : ℕ), Visit A v p.1 p.2 J i ∧ E.write (J.cut i)=z

namespace Book
variable (B : D.Book A E)
include B

theorem disjoint {a b : Branch × FreeData} {z : Z}
    (e : witness A E tag v M a z) (r : witness A E tag v M b z) : a=b := by
  obtain ⟨J,i,p,t⟩ := e
  obtain ⟨Q,j,q,d⟩ := r
  exact p.decode q (B.read _ _ (J.good A p.paid D.root p.size)
    (Q.good A q.paid D.root q.size) (t.trans d.symm))

theorem distinct (r : (D.tests tag leaves).cap v.W M 9) :
    ∃ F : Branch × FreeData → Z, Set.InjOn F ↑((D.tests tag leaves).green v.W M ×ˢ A.free) ∧
      ∀ l∈(D.tests tag leaves).green v.W M, ∀ x∈A.free, witness A E tag v M (l,x) (F (l,x)) := by
  let S := (D.tests tag leaves).green v.W M ×ˢ A.free
  have ex (a : Branch × FreeData) : ∃ z, a∈S → witness A E tag v M a z := by
    by_cases e : a∈S
    · obtain ⟨u,b⟩ := Finset.mem_product.mp e
      obtain ⟨J,i,p⟩ := visit r u b
      exact ⟨_,fun _ => ⟨J,i,p,rfl⟩⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose F h using ex
  refine ⟨F,?_,fun _ l _ u => h _ (Finset.mem_product.mpr ⟨l,u⟩)⟩
  intro a u b d e
  exact B.disjoint (h _ u) (e.symm ▸ h _ d)

end Book
end Mount
end
end Barrier.Lift

