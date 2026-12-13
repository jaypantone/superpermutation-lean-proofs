import Triad.WinPoint

/-! Lift elementary stationary rotations, keeping a point with all
its outside letters. A mask is unique even if it is defined from
one of several different winning orders. -/
namespace Barrier.Lift
noncomputable section
open Gap Tracks
open scoped Classical

structure Local (α : Type) (g : ℕ) where
  W : Gaps α g
  x : α

variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g}
  {k : Fin g} {M N : Mask g} {B : Pair α}

def Rot (u : Local α g) (k : Fin g) (v : Local α g) :=
  ∃ b, u.W k=[v.x,b] ∧ v.W k=[b,u.x] ∧ ∀ j, j≠k → v.W j=u.W j

theorem Rot.eq {u v w : Local α g} (h : Rot u k v) (p : Rot u k w) : v=w := by
  obtain ⟨b,s,t,r⟩ := h
  obtain ⟨c,x,y,z⟩ := p
  obtain ⟨d,e⟩ := List.cons.inj (s.symm.trans x)
  obtain rfl := (List.cons.inj e).1
  have f : v.W=w.W := by
    funext j
    by_cases q : j=k
    · subst j;rw [t,y]
    rw [r _ q,z _ q]
  cases v; cases w; congr

theorem Rot.three {u v : Local α g} (h : Rot u k v) :
    ∃ w, Rot v k w ∧ Rot w k u := by
  obtain ⟨b,s,t,r⟩ := h
  refine ⟨⟨Function.update u.W k [u.x,v.x],b⟩,⟨_,t,by simp,?_⟩,⟨_,by simp,s,?_⟩⟩
  · intro j ne; simp [Function.update_of_ne ne,r _ ne]
  intro j ne; simp [Function.update_of_ne ne]

theorem Rot.inverse {u v w : Local α g} (h : Rot u k v) (p : Rot w k v) : u=w := by
  obtain ⟨_,b,c⟩ := h.three
  obtain ⟨_,q,r⟩ := p.three
  obtain rfl := b.eq q
  exact c.eq r

theorem Contest.Claim.unique {C : Contest β g} {n : ℕ} {X : Data β (Fin g)}
    (e : C.Claim n i M X) (f : C.Claim n i N X) : M=N := by
  obtain ⟨_,U,_,rfl,u,h⟩ := e
  obtain ⟨_,V,_,rfl,v,p⟩ := f
  have s : (C.policy n).Shift i U V :=
    ⟨fun j nw => (u j nw).trans (v j nw).symm,h.trans p.symm⟩
  exact s.mask (high _ _)

namespace Point

def scan (F : Fleet α β) (i : ℕ) (P : Point α g) : Local (β i) g :=
  ⟨F.data P.W i,F.name i P.x⟩

structure Live (F : Fleet α β) (R : Relays β g) (a : List α) (o : α)
    (P : Point α g) (i : ℕ) (M : Mask g) : Prop extends Sound F a o P i where
  claim : R.Claim F.count i M (F.data P.W)

theorem Admitted.live (h : Admitted F R a o P i M) : Live F R a o P i M :=
  ⟨h.toSound,h.claim⟩

theorem Live.unique (h : Live F R a o P i M) (p : Live F R a o P j N) : i=j ∧ M=N := by
  have e : i=j := by
    by_contra t
    have q := F.single i j t _ h.mobile
    rw [p.mobile] at q
    contradiction
  subst j
  exact ⟨rfl,h.claim.unique p.claim⟩

def replace (P : Point α g) (k : Fin g) (B : Pair α) : Point α g :=
  ⟨P.A,Function.update P.W k (B.rotate P.x).text,B.a⟩

def Step (F : Fleet α β) (i : ℕ) (P : Point α g) (k : Fin g) (Q : Point α g) :=
  F.belongs i P.x=true ∧ ∃ B : Pair α, B.Fits (F.belongs i) (P.W k) ∧ Q=P.replace k B

theorem Step.rot (h : Step F i P k Q) : Rot (P.scan F i) k (Q.scan F i) := by
  obtain ⟨m,B,t,rfl⟩ := h
  refine ⟨F.name i B.b,?_,?_,?_⟩
  · simp [scan,Fleet.data,project,t.project,replace]
  · simp [scan,Fleet.data,project,replace,(t.next m).project]
    exact ⟨rfl,rfl⟩
  intro j e
  simp [scan,Fleet.data,project,replace,Function.update_of_ne e]

theorem Sound.lift {v : Local (β i) g} (h : P.Sound F a o i) (u : Rot (P.scan F i) k v) :
    ∃ Q, Step F i P k Q ∧ Q.scan F i=v := by
  have vrot := u
  obtain ⟨b,r,_⟩ := u
  have z : (P.W k).filter (F.belongs i)=[F.letter i v.x,F.letter i b] := by
    rw [← show project (F.belongs i) P.W k=(P.W k).filter (F.belongs i) from rfl,
      ← F.readback]
    change ((P.scan F i).W k).map _=_
    rw [r];rfl
  obtain ⟨B,p,_⟩ := Pair.choose z
  have w : Step F i P k (P.replace k B) := ⟨h.mobile,B,p,rfl⟩
  exact ⟨_,w,w.rot.eq vrot⟩

end Point
end
end Barrier.Lift

