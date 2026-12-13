import Triad.IndexChange

/-! The edge location also depends only on the physical box.
The edge being incremented is above every edge read into a signature. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

def edge (z : Box) : Lamp :=
  let h := if z.height=z.level then z.level+1 else z.height
  ⟨h,fun i => if h≤ i then z.address i else 0⟩

theorem edge_eq (e : p.d≤h) : edge (p.box h)=whereAt p h := by
  unfold edge whereAt lamp
  dsimp only [box]
  congr 1
  funext i
  change (if (if h=p.d then p.d+1 else h)≤ i then
      (if h≤ i ∧ p.d≤ i then p.addr i else 0) else 0)=
      (if (if h=p.d then p.d+1 else h)≤ i then p.addr i else 0)
  split_ifs <;> omega

theorem tree_next (e : TreeTransfer K c p h X Y w) : Next X Y := by
  refine ⟨e.time,?_,e.latent,?_⟩
  · rw [e.pre.1,e.post.1]
    have := e.job.legal.kind
    change p.fromKind≠p.toKind
    unfold fromKind toKind
    split_ifs <;> omega
  rw [e.pre.1,e.post.1]
  change near p.fromLevel p.toLevel
  unfold near fromLevel toLevel
  split_ifs <;> omega

theorem final_next (e : EndTransfer c i X Y w) : Next X Y := by
  refine ⟨e.time,?_,e.latent,?_⟩
  · rw [e.pre.1,e.post.1]
    exact changes i c.k
  rw [e.pre.1,e.post.1]
  exact ⟨Nat.le_succ _,Nat.le_succ _⟩

theorem tree_sign (e : TreeTransfer K c p h X Y w) : Y.sign=lastSig p K X.light := by
  rw [e.post.2,lastSig,lastSig]
  have l : p.target.level≤p.d := by change p.toLevel≤_;unfold toLevel;split <;> omega
  rw [reads_eq p.target K (L:=Y.light) (R:=X.light) _]
  intro u j
  rw [e.light]
  apply raised_elsewhere
  intro eq
  have a := higher p e.lo
  rw [←eq,j] at a
  omega

theorem path_change (e : TreeTransfer K c p h X Y w) :
    Y.path c.H-X.path c.H= -1+correction p.op X.sign.lamp := by
  have u : X.path c.H + onPath p.source c.H X.light=0 := by
    rw [Badge.path,e.pre.1,neg_add_cancel]
  have k := preserves e.job.legal e.lo e.hi u
  rw [←e.light,←e.post.1] at k
  have y : Y.path c.H=X.path c.H-1+correction p.op (reads p.source K X.light) :=
    (eq_neg_of_add_eq_zero_left k).symm
  rw [y,e.pre.2]
  change _= -1+correction p.op (reads p.source K X.light)
  abel

theorem last_path (e : EndTransfer c i X Y w) : Y.path c.H=X.path c.H := by
  have b (j : ℕ) : (Badge.pos c j).kind≠2 := by
    change kind c.k j≠2
    unfold kind
    split <;> omega
  rw [Badge.path,Badge.path,e.light,e.pre.1,e.post.1,onPath,onPath,ite_eq_right (b _),
    ite_eq_right (b _)]
  congr 2
  apply Finset.sum_congr rfl
  intro j r
  have t : c.H+1≤j := (Finset.mem_Icc.mp r).1
  unfold tracked
  congr 2
  funext k
  by_cases m : j≤k
  · have off (j : ℕ) : k ≠ (Badge.pos c j).level := show k≠c.H by omega
    rw [ite_eq_left m,ite_eq_left m,placeAt,placeAt,ite_eq_right (off _),ite_eq_right (off _)]
    rfl
  rw [ite_eq_right m,ite_eq_right m]

end
end Barrier.Lift.Wiring

