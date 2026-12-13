import Triad.Contest

/-! Projected runs receive an entry and an exit site at a fixed mask.
Their separation suffices for actual full walks on all tracks. -/
namespace Barrier.Lift
noncomputable section
open Gap Tracks Passage Circle
open scoped Classical

variable {α : Type} {β : ℕ → Type} {g i j : ℕ} {M N : Mask g}

structure Relays (β : ℕ → Type) (g : ℕ) extends Contest β g where
  run : (i : ℕ) → Mask g → Gaps (β i) g → β i → Fin g → Fin g → Prop
  picked : ∀ i M W x a b, run i M W x a b → select i M W x
  clear : ∀ i M W x a b, run i M W x a b → M b=0

def DisjointRuns (R : Relays β g) :=
  ∀ i M W V x y a b c d Z k m l n,
    R.run i M W x a b → R.run i M V y c d →
    Insertion W x Z k m → Insertion V y Z l n →
    Visits a.val b.val ⟨k.val,m⟩ → Visits c.val d.val ⟨l.val,n⟩ →
    (∀ j, (Z j).Nodup) → (∀ j j' v, v∈Z j → v∈Z j' → j=j') →
    W=V ∧ x=y ∧ a=c ∧ b=d

namespace Fleet
variable {F : Fleet α β} {A : Plan α g} {W : Gaps α g}

theorem simple (F : Fleet α β) (h : (word A W).Nodup) (i : ℕ) (j : Fin g) :
    (F.data W i j).Nodup := by
  apply List.Nodup.of_map (F.letter i)
  rw [F.readback]
  exact (one_gap h j).filter _

end Fleet

structure Granted (F : Fleet α β) (R : Relays β g) (o : α) (T : Trip α g) (i : ℕ)
    (M : Mask g) : Prop where
  valid : T.Valid F.anchor (F.belongs i) o
  wins : R.Claim F.count i M (F.data T.W)
  runs : R.run i M (F.data T.W i) (F.name i T.x) T.i T.j

namespace Granted
variable {F : Fleet α β} {R : Relays β g} {o : α} {T S : Trip α g}
  {Z : Gaps α g} {r s : Row α}

theorem identify (a : Granted F R o T i M) (t : Trip.Seen (F.belongs i) T r Z)
    (n : (word T.A Z).Nodup) :
    R.lead F.count (F.data Z)=some i ∧ R.mask F.count i (F.data Z)=M := by
  obtain ⟨v,_,_,k,_⟩ := F.seen t
  exact a.wins.pay k.deletes (R.picked _ _ _ _ _ _ a.runs) v (F.unique n _)

theorem compare (a : Granted F R o T i M) (b : Granted F R o S j N)
    (c : T.Sighting r) (d : S.Sighting s) (e : List.IsRotated r.1 s.1)
    (dis : DisjointRuns R) : i=j ∧ M=N ∧ T=S := by
  obtain ⟨h,Z,y,v,n⟩ := a.valid.meeting b.valid c d e
  obtain ⟨u,t⟩ := a.identify y n
  obtain ⟨q,l⟩ := b.identify v (by rw [←h];exact n)
  obtain rfl := Option.some.inj (u.symm.trans q)
  obtain rfl := t.symm.trans l
  obtain ⟨_,_,_,x',w⟩ := F.seen y
  obtain ⟨_,_,_,y',z⟩ := F.seen v
  obtain ⟨p,r,k,g⟩ := dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.runs b.runs x' y' w z
    (F.simple n _) (F.unique n _)
  exact ⟨rfl,rfl,Trip.same_trip a.valid b.valid c d e
    ⟨h,F.name_eq a.valid.mobile b.valid.mobile r,k,g,F.read_eq p⟩⟩

end Granted
end
end Barrier.Lift

