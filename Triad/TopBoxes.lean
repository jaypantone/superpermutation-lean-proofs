import Triad.Concrete

/-! The cap may be imposed on any collection of physical top boxes
containing the top candidates of this prefix. In particular it can
cover all boxes at that height, including unvisited tree boxes. -/
namespace Barrier.Device
noncomputable section
open Timeline Timeline.Job
variable {W C A : Type*} {D : Device W C A} {K : Arity} {H n : ℕ} {f : ℕ → Job}

theorem Laws.cover_all (L : D.Laws K H) (a : Script K H n f)
    (time : ℕ) (top : Box → Prop) (used : ∀ i, i<n → top ((f i).box H))
    (y : Virtual W Entry) (cut : (D.layout H f).Cut n y.raw)
    (cap : ∀ z, top z → 9 ≤ D.grade y.raw z) :
    ∃! x, D.Origin H f time n x y ∧ (∀ z, top z → 8 ≤ D.grade x.raw z) := by
  obtain ⟨x,⟨p,m⟩,_⟩ := Controller.reach_cut (D.control H f time) n top
    (fun _ l => L.good a.toWalk l) (fun _ l => L.stable time a.toWalk a.root l) y cut cap
  have h : D.Origin H f time n x y := by
    refine (L.decode a.toWalk a.root).mpr ⟨p,?_⟩
    rintro z ⟨i,l,rfl⟩
    exact m _ (used i l)
  exact ⟨x,⟨h,m⟩,fun _ h' => L.unique a.toWalk a.root h'.1 h⟩

end
end Barrier.Device

