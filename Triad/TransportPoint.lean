import Triad.LocalShift

/-! Stationary rotations preserve the alphabet, every other
projection, all stationary counts and the winning claim. -/
namespace Barrier.Lift
noncomputable section
open Gap Tracks
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g}
  {k : Fin g} {M : Mask g} {B : Pair α}

theorem frame_perm (P : List α) (a : α) (R : List α) (b x : α) (Q : List α) :
    (a::frame P b R x Q).Perm (x::frame P a R b Q) := by
  have z := turn_perm P a [] b R x Q
  exact List.perm_middle.symm.trans z

namespace Point

theorem Step.body (h : Step F i P k Q) : Q.body.Perm P.body := by
  obtain ⟨_,B,t,rfl⟩ := h
  simp only [Point.body,line,replace,Lift.replace]
  rw [pieces P.A P.W k,t.eq]
  simpa [Pair.rotate,Pair.text,frame] using
    frame_perm (left P.A P.W k++B.p) B.a B.r B.b P.x (B.q++right P.A P.W k)

theorem Step.sound (h : Step F i P k Q) (b : P.Sound F a o i) :
    Q.Sound F a o i := by
  have c := h.body.trans b.perm
  obtain ⟨m,B,t,rfl⟩ := h
  refine ⟨⟨b.clean.1,?_⟩,b.root.all _,c,t.a⟩
  intro j x e
  by_cases ne : j=k
  · subst j
    simp only [replace,Function.update_self] at e
    have p : x∈P.x::P.W k := by
      rw [t.eq]
      exact (frame_perm B.p B.a B.r B.b P.x B.q).mem_iff.mp (List.mem_cons_of_mem _ e)
    rcases List.mem_cons.mp p with rfl|r
    · exact F.away i _ m
    exact b.clean.2 _ _ r
  simp only [replace,Function.update_of_ne ne] at e
  exact b.clean.2 _ _ e

theorem Step.outside (h : Step F i P k Q) (j : ℕ) (ne : j≠i) : F.data P.W j=F.data Q.W j := by
  obtain ⟨m,B,t,rfl⟩ := h
  symm
  refine F.others (i:=i) ?_ j ne
  intro J d
  simp only [replace,projection_edit,t.outside m d]
  exact Function.update_eq_self k _

theorem Step.population (h : Step F i P k Q) :
    Gap.population (F.data P.W i)=Gap.population (F.data Q.W i) := by
  obtain ⟨b,u,v,w⟩ := h.rot
  funext j
  change ((P.scan F i).W j).length=((Q.scan F i).W j).length
  by_cases ne : j=k
  · subst j; rw [u,v];rfl
  rw [w _ ne]

theorem Step.load (h : Step F i P k Q) : F.load i P.W=F.load i Q.W := by
  funext j
  unfold Fleet.load Passage.total
  apply Finset.sum_congr rfl
  intro l w
  rw [Policy.occupancy,Policy.occupancy,h.outside l (Finset.mem_erase.mp w).1]

theorem Step.live (h : Step F i P k Q) (b : P.Live F R a o i M) : Q.Live F R a o i M :=
  ⟨h.sound b.toSound,b.claim.shift h.outside h.population⟩

theorem Step.unique (n : a.Nodup) (b : P.Sound F a o i)
    (h : Step F i P k Q) (r : Step F i P k D) : Q=D := by
  obtain ⟨_,B,t,rfl⟩ := h
  obtain ⟨_,C,u,rfl⟩ := r
  have e := t.ext u (one_gap (A:=P.A) (List.nodup_cons.mp (b.ready n)).2 k)
  rw [e]

theorem Step.three (h : Step F i P k Q) : ∃ D, Step F i Q k D ∧ Step F i D k P := by
  obtain ⟨m,B,t,rfl⟩ := h
  have p : (B.rotate P.x).Fits (F.belongs i) ((P.replace k B).W k) := by
    simp only [replace,Function.update_self]
    exact t.next m
  let D := (P.replace k B).replace k (B.rotate P.x)
  refine ⟨D,⟨t.a,_,p,rfl⟩,t.b,(B.rotate P.x).rotate B.a,?_,?_⟩
  · simp only [D,replace,Function.update_self]
    exact p.next t.a
  simp only [D,replace,Pair.rotate,Function.update_idem]
  rw [show (Pair.mk B.p B.a B.r B.b B.q).text=P.W k from t.eq.symm,Function.update_eq_self]

end Point
end
end Barrier.Lift

