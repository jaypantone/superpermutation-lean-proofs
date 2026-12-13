import Triad.Wheel

/-! Any list of different selected checkpoints gives a family of
pairwise disjoint closed walks. The distinguished last resident may
depend on the principal label only. -/
namespace Barrier.Lap
open Hooks

structure Checkpoint (m : ℕ) (o : U → U) where
  x : U
  p : ℕ
  q : Queue
  small : p<2
  endAt : Ends q (o x)
  plan : Plan m x p q

variable {α : Type} {a : List α} {k : ℕ} {o : U → U}
  {c d : Checkpoint a.length o} {u v : List (Move α)}

theorem disjoint (b : Base a) (m : a.length=2*k)
    (f : Wheel a c.x c.p c.q k u) (g : Wheel a d.x d.p d.q k v)
    (ne : c≠d) (s : Move α) (hs : s∈u) (t : Move α) (ht : t∈v) :
    separate s t := by
  intro clash
  obtain ⟨i,e,r⟩ := f.seen _ hs
  obtain ⟨j,p,z⟩ := g.seen _ ht
  obtain ⟨x,q,l⟩ := InLap.unique b (c.plan.lap i) o c.endAt d.endAt r z clash
  have diff := b.distinct.rotate_congr (List.length_pos_iff.mp b.long) _ _ l
  have := c.small
  have := d.small
  rw [Nat.mod_eq_of_lt (by omega : c.p+2*i<a.length),
    Nat.mod_eq_of_lt (by omega : d.p+2*j<a.length)] at diff
  have same : c.p=d.p := by omega
  apply ne
  cases c; cases d
  simp only at x q same
  congr

structure Wheels (a : List α) (o : U → U) (k : ℕ) (S : List (Checkpoint a.length o))
    (ws : List (List (Move α))) : Prop where
  count : ws.length=S.length
  origin : ∀ w∈ws, ∃ c∈S, Wheel a c.x c.p c.q k w
  once : ws.flatten.Pairwise separate

theorem wheels (b : Base a) (m : a.length=2*k)
    (S : List (Checkpoint a.length o)) (unique : S.Nodup) :
    ∃ ws, Wheels a o k S ws := by
  induction S with
  | nil => exact ⟨[],rfl,by simp,.nil⟩
  | cons c S ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp unique
    obtain ⟨ws,r⟩ := ih nd
    obtain ⟨u,f⟩ := wheel b c.plan c.endAt c.small m
    refine ⟨u::ws,by simp [r.count],?_,?_⟩
    · intro v e
      rcases List.mem_cons.mp e with rfl|h
      · exact ⟨_,List.mem_cons_self,f⟩
      obtain ⟨d,p,q⟩ := r.origin _ h
      exact ⟨_,List.mem_cons_of_mem _ p,q⟩
    rw [List.flatten_cons,List.pairwise_append]
    refine ⟨f.once,r.once,?_⟩
    intro i l j h
    obtain ⟨v,p,w⟩ := List.mem_flatten.mp h
    obtain ⟨d,e,q⟩ := r.origin v p
    exact disjoint b m f q (fun same => ne (same.symm ▸ e)) _ l j w

theorem Wheels.shows {S : List (Checkpoint a.length o)} {ws : List (List (Move α))}
    (h : Wheels a o k S ws) {w : List (Move α)} (e : w∈ws) :
    ∀ r∈w, Represents a r ∧ (r.2=0 ∨ r.2=2) := by
  intro r m
  obtain ⟨_,_,g⟩ := h.origin _ e
  obtain ⟨_,_,M,t,d⟩ := g.seen r m
  exact d.rep t.good

end Barrier.Lap

