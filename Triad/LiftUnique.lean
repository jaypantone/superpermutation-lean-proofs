import Triad.TurnView

/-! A repeated circular order forces a common anchor sequence and
a common gap array. If the projected visits identify the same track
run then the full interleavings coincide as well. -/
namespace Barrier.Lift.Trip
open Passage
variable {α : Type} {g : ℕ} {I J G : α → Bool} {T S : Trip α g}
  {r t : Row α} {o : α} {Z : Gaps α g}

theorem Valid.meeting (a : T.Valid G I o) (b : S.Valid G J o) (c : T.Sighting r)
    (d : S.Sighting t) (e : List.IsRotated r.1 t.1) :
    T.A=S.A ∧ ∃ Z, Seen I T r Z ∧ Seen J S t Z ∧ (word T.A Z).Nodup := by
  obtain ⟨U,m,f⟩ := a.seen c
  obtain ⟨V,n,k⟩ := b.seen d
  have p := f.view.nodup_iff.mpr ((a.full c).nodup_iff.mpr a.nodup)
  have q := (a.root.all U).eq (b.root.all V) p (f.view.trans (e.trans k.view.symm))
  obtain ⟨h,rfl⟩ := m.unique n q
  exact ⟨h,U,f,k,p⟩

def Aligned (I : α→Bool) (T S : Trip α g) :=
  T.A=S.A ∧ T.x=S.x ∧ T.i=S.i ∧ T.j=S.j ∧ project I T.W=project I S.W

variable {s : Row α}

theorem same_charge (l : Aligned I T S) (c : T.Sighting r) (d : S.Sighting t)
    (y : Seen I T r Z) (v : Seen I S t Z) (n : (word T.A Z).Nodup) : r.2=t.2 := by
  obtain ⟨i,u,a,_,p⟩ := y.own
  obtain ⟨j,w,b,_,q⟩ := v.own
  rw [l.2.1,l.2.2.2.2] at a
  obtain ⟨rfl,rfl⟩ := a.same b (fun k => (one_gap n k).filter _)
  have zero {K : Trip α g} {z : Row α} (h : K.Sighting z) : z.2=0 ∨ z.2=2 := by
    rcases h with ⟨_,_,d⟩|m
    · left;rw [d.form]
    exact Or.inr m.1
  rw [l.2.2.2.1] at p
  have := p.trans q.symm
  have := zero c
  have := zero d
  omega

theorem same_base (a : T.Valid G I o) (b : S.Valid G I o)
    (c : T.Sighting r) (d : S.Sighting t) (e : List.IsRotated r.1 t.1)
    (l : Aligned I T S) (u : r.2=t.2) : T.D=S.D := by
  have eq := l.2.1
  rcases c with ⟨i,_,f⟩|f <;> rcases d with ⟨j,_,k⟩|k
  · rw [a.start] at f
    rw [b.start,←eq] at k
    have p := (a.root.put _ f.pos T.x).eq (b.root.put _ k.pos T.x)
      ((put_perm T.D T.x i).nodup_iff.mpr a.nodup) (f.cut.trans (e.trans k.cut.symm))
    exact (same f.lim a.nodup p k.lim).1
  · rw [f.form,k.1] at u;contradiction
  · rw [k.form,f.1] at u;contradiction
  have q : [T.toPair.a,T.toPair.b]=[S.toPair.a,S.toPair.b] := by
    have z : project I T.W T.j=project I S.W S.j := by rw [l.2.2.2.1,l.2.2.2.2]
    exact a.target.project.symm.trans (z.trans b.target.project)
  simp only [List.cons.injEq,and_true] at q
  rw [←eq,←q.1,←q.2] at k
  have z := Face.original a.left_root b.left_root (by rw [a.start];exact a.nodup) f k e
  rw [←a.start,←b.start,z.1,z.2.1,z.2.2,q.1,q.2]

theorem same_trip (a : T.Valid G I o) (b : S.Valid G I o)
    (c : T.Sighting r) (d : S.Sighting t) (e : List.IsRotated r.1 t.1)
    (l : Aligned I T S) : T=S := by
  obtain ⟨_,Z,y,v,n⟩ := a.meeting b c d e
  have q := same_base a b c d e l (same_charge l c d y v n)
  have w := (a.clean.unique b.clean q).2
  have h := a.source
  have k := a.target
  rw [w,l.2.2.1] at h
  rw [w,l.2.2.2.1] at k
  have g : S.D.Nodup := (List.nodup_cons.mp b.nodup).2
  have p := h.ext b.source (one_gap g _)
  have z := k.ext b.target (one_gap g _)
  obtain ⟨u,x,i,j,_⟩ := l
  cases T;cases S
  simp only at p z u x i j w
  congr

end Barrier.Lift.Trip

