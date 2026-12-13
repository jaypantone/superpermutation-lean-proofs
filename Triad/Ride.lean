import Triad.TrackCost

/-! Assign each trip one certified literal walk. The choice only
depends on the input order, its mobile and the two sites. -/
namespace Barrier.Lift
noncomputable section
open Passage Assemble
open scoped Classical
variable {α : Type} {β : ℕ→Type} {g : ℕ} {o : α} {a : List α}
  {F : Fleet α β} {R : Relays β g} {T S : Trip α g}

abbrev Port (α : Type) := List α × ℕ
namespace Trip

def src (T : Trip α g) : Port α := (T.beginAt,T.mark)
def dst (T : Trip α g) : Port α := (T.endAt,T.nextMark)
def body (T : Trip α g) := T.x::T.D
def records (T : Trip α g) (t : List (Row α)) :=
  Walk T.beginAt t T.endAt ∧ t.Pairwise Different ∧ (t.map Prod.snd).sum=T.fee ∧
  T.m+T.mark+T.fee=t.length+T.nextMark+T.wrap*T.m ∧ ∀ r∈t, T.Sighting r

def rows (T : Trip α g) :=
  if h : ∃ t, T.records t then Classical.choose h else []

theorem done {G I : α→Bool} (h : T.Valid G I o) : T.records T.rows := by
  have z : ∃ t, T.records t := h.forward
  unfold rows
  rw [dite_eq_left z]
  exact Classical.choose_spec z

theorem bound (p : T.body.Perm a) : T.m=a.length-1 := by
  rw [←p.length_eq,body,List.length_cons,Nat.add_sub_cancel]
  rfl

theorem start_perm (T : Trip α g) : T.src.1.Perm T.body := base_perm _ _ _

end Trip

def Eligible (F : Fleet α β) (R : Relays β g) (a : List α) (o : α) (T : Trip α g) :=
  T.body.Perm a ∧ ∃ i M, Granted F R o T i M

theorem Eligible.done (p : Eligible F R a o T) : T.records T.rows := by
  obtain ⟨_,_,_,h⟩ := p
  exact Trip.done h.valid

theorem Eligible.both (p : Eligible F R a o T) :
    T.src.1.Perm a ∧ T.dst.1.Perm a ∧ T.src.2≤a.length-1 ∧ T.dst.2≤a.length-1 := by
  have h := T.start_perm.trans p.1
  exact ⟨h,(walk_perm p.done.1).symm.trans h,(Nat.sub_le _ _).trans (Trip.bound p.1).le,
    (Nat.sub_le _ _).trans (Trip.bound p.1).le⟩

theorem distinct {L : List (Trip α g)} (dis : DisjointRuns R)
    (h : ∀ T∈L, Eligible F R a o T) (n : L.Nodup) :
    (L.flatMap Trip.rows).Pairwise Different := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ e => (h _ e).done.2.1,?_⟩
  apply n.pairwise_of_forall_ne
  intro T t S s ne r u v w e
  obtain ⟨_,_,q⟩ := (h _ t).2
  obtain ⟨_,_,k⟩ := (h _ s).2
  exact ne (q.compare k ((h _ t).done.2.2.2.2 _ u) ((h _ s).done.2.2.2.2 _ w) e dis).2.2

end
end Barrier.Lift

