import Triad.ReadFilm

/-! Turn local encoder equations into the counts used for the affine
translation argument, uniformly over tag maps and label orders. -/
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

namespace Book

def reels (B : D.Book A E) (tag : α → Triad.Tag s) (L : Gap.Labels α) (leaves : Finset Branch)
    (h : 1≤L.size) (n : k^6≤D.c.A^D.c.k) :
    (B.studio tag L).Reels (D.tests tag leaves) k FreeData where
  cert := B.cert tag L n
  size := h
  stable := D.P.stable tag D.K D.c leaves
  deck := E.deck
  free := A.free
  room := E.room
  shift := B.offset tag
  first x := E.write (FreeData.initial D.c x)
  covers := by
    rintro f M _ ⟨J,p,rfl⟩
    refine ⟨J.start.free,p,?_⟩
    change _=E.write (J.cut 0)
    rw [J.first D.tree]
    rfl
  resume := by
    rintro M v _ ⟨J,p,rfl⟩ e r
    obtain ⟨Q,u,d,a⟩ := restart (D:=D) (tag:=tag) (J:=J) p e r
    exact ⟨film E Q,⟨Q,u,rfl⟩,d,congrArg E.write a⟩
  leaves := by
    intro M v r
    obtain ⟨F,d,i⟩ := B.distinct r
    refine ⟨F,d,?_⟩
    intro l e x q
    obtain ⟨J,j,p,t⟩ := i l e x q
    refine ⟨?_,film E J,j,⟨J,p.paid,rfl⟩,p.size,p.raw,t⟩
    rw [←t]
    exact B.issued _ (J.good A p.paid D.root p.size)

def press (B : D.Book A E) (tag : α → Triad.Tag s) (L : Gap.Labels α) (leaves : Finset Branch)
    (h : 1≤L.size) (n : k^6≤D.c.A^D.c.k) : Press α g k Z FreeData :=
  (B.reels tag L leaves h n).press

end Book
end Mount
end
end Barrier.Lift

