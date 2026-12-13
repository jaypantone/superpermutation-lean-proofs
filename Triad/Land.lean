import Triad.LongCourse

/-! The physical port at a visited gap depends only on the full
point, the track and the index of the gap. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}

variable {u v : Port α} {l : Fin g} {E : Edge α g} {d : Dart (Point α g) g}

def boundary (P : Point α g) (k : Fin g) (D : Pair α) : Port α :=
  let n := offset P.A P.W k D.d
  (base P.line P.x n,P.line.length-n)

def Land (F : Fleet α β) (i : ℕ) (P : Point α g) (k : Fin g) (u : Port α) :=
  ∃ D : Pair α, D.Fits (F.belongs i) (P.W k) ∧ u=boundary P k D

theorem Land.unique (n : a.Nodup) (p : P.Sound F a o i)
    (h : Land F i P k u) (r : Land F i P k v) : u=v := by
  obtain ⟨D,t,rfl⟩ := h
  obtain ⟨B,q,rfl⟩ := r
  rw [t.ext q (one_gap (A:=P.A) (List.nodup_cons.mp (p.ready n)).2 k)]

theorem Point.Step.land (h : Point.Step F i P k Q) : ∃ u, Land F i Q k u := by
  obtain ⟨m,B,t,rfl⟩ := h
  refine ⟨_,B.rotate P.x,?_,rfl⟩
  simp only [Point.replace,Function.update_self]
  exact t.next m

theorem Trip.destination {T : Trip α g} (b : T.toPair.Fits (F.belongs i) (T.W T.j))
    (x : F.belongs i T.x=true) : Land F i T.afterTurn T.j T.dst := by
  have e (j : Fin g) : (T.W j).length=(T.advance j).length := by
    by_cases h : j=T.j
    · subst j;rw [advance,Function.update_self,b.shift]
    simp [advance,Function.update_of_ne h]
  have len : T.m=(word T.A T.advance).length := by
    simp only [m,D,word,List.length_flatMap,band,List.length_cons,e]
  have w : T.goal=offset T.A T.advance T.j (T.toPair.rotate T.x).d := offset_constant e
  refine ⟨T.toPair.rotate T.x,?_,?_⟩
  · simp only [afterTurn,advance,Function.update_self]
    exact b.next x
  simp only [afterTurn,dst,boundary,Point.line,endAt,nextMark,w,len]

structure Reached (F : Fleet α β) (B : Catalogue β g) (i : ℕ) (M : Mask g)
    (P : Point α g) (k : Fin g) (u : Port α) : Prop where
  land : Land F i P k u
  seen : ∃ C, B.allowed i M C ∧ C.landed (P.scan F i) k

theorem Catalogue.Kept.arrive (h : Kept F R a o B i M J)
    (p : d∈J.path) (q : Land F i d.t d.k u) : Reached F B i M d.t d.k u :=
  ⟨q,_,h.matchPath,Course.landed.map _ ⟨_,p,rfl,rfl⟩⟩

theorem Catalogue.Kept.issue (b : B.Regular R a.length) (n : a.Nodup)
    (h : Kept F R a o B i M J) (p : d∈J.path) (r : Reached F B i M d.s k u) :
    ∃ T : Trip α g, Granted F R o T i M ∧ T.point=d.s ∧ T.i=k ∧ T.j=d.k ∧
      T.src=u ∧ Reached F B i M d.t d.k T.dst := by
  obtain ⟨D,e,rfl⟩ := r.land
  obtain ⟨C,c,v⟩ := r.seen
  obtain ⟨ne,q⟩ := b.incident _ _ _ _ _ _ _ c h.matchPath v
    (Course.fired.map _ ⟨_,p,rfl,rfl⟩)
  have z := h.full.state p
  obtain ⟨m,l,t,w⟩ := h.full.runs d p
  let T : Trip α g := ⟨d.s.A,d.s.W,d.s.x,k,d.k,D,l⟩
  refine ⟨T,⟨⟨z.clean,z.root,z.toSound.ready n,m,F.away _ _ m,e,t,ne⟩,z.claim,q⟩,
    rfl,rfl,rfl,rfl,h.arrive p ?_⟩
  rw [w]
  exact Trip.destination (T:=T) t m

end
end Barrier.Lift

