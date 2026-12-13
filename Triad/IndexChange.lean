import Triad.SameBill

/-! Only the box is needed to know the change of address.
A return clears the terminal and a step advances the child. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

def indexChange (z : Box) : Fields := fun i =>
  if i=z.level ∧ z.kind=3 then trits (z.child+1)-trits z.child
  else if i+1=z.level ∧ z.kind=2 then -trits z.terminal else 0

theorem at_level (p : Job) (l : 1≤p.d) : placeAt p.source p.d=p.a ∧
    placeAt p.target p.d=(if p.op=3 then p.a+1 else p.a) := by
  simp only [placeAt,source,target,fromLevel,toLevel,fromCount,toCount,Job.path,a]
  split_ifs <;> omega

theorem below (p : Job) (l : i<p.d) :
    placeAt p.source i=(if i+1=p.d ∧ p.op=2 then p.r else 0) ∧ placeAt p.target i=0 := by
  simp only [placeAt,source,target,fromLevel,toLevel,fromCount,toCount,Job.path]
  split_ifs <;> omega

theorem above (p : Job) (l : p.d < i) :
    placeAt p.source i=p.addr i ∧ placeAt p.target i=p.addr i := by
  simp only [placeAt,source,target,fromLevel,toLevel,Job.path]
  split_ifs <;> omega

theorem indexChange_at (p : Job) (h i : ℕ) : indexChange (p.box h) i =
    if i=p.d ∧ p.op=3 then trits (p.a+1)-trits p.a
    else if i+1=p.d ∧ p.op=2 then -trits p.r else 0 := by
  unfold indexChange
  by_cases u : p.op=2
  · simp only [box,ite_eq_left u]
  have t : (p.box h).kind≠2 := u
  simp only [t,u,and_false,ite_false]
  rfl

theorem index_delta (l : TreeTransfer K c p h X Y w) : address Y-address X=indexChange (p.box h) := by
  funext i
  rw [Pi.sub_apply,address,address,l.pre.1,l.post.1]
  rcases lt_trichotomy i p.d with a|a|a
  · obtain ⟨u,v⟩ := below p a
    rw [u,v,trits_zero,zero_sub]
    rw [indexChange_at]
    split_ifs <;> first | omega | rfl | simp
  · subst i
    obtain ⟨u,v⟩ := at_level p l.job.legal.level
    rw [u,v]
    rw [indexChange_at]
    split_ifs <;> first | omega | rfl | simp
  obtain ⟨u,v⟩ := above p a
  rw [u,v,sub_self]
  rw [indexChange_at]
  split_ifs <;> first | omega | rfl

theorem SameStep.unchanged (e : SameStep c X Y V W) (l : TreeTransfer K c p h V W w) (m : p.d≤ i)
    (t : i=p.d → p.op≠3) : placeAt X.place i=placeAt Y.place i := by
  have r := congrFun (e.index.trans (index_delta l)) i
  rw [Pi.sub_apply,indexChange_at] at r
  split_ifs at r <;> first | omega | exact trits_inj (sub_eq_zero.mp r).symm

end
end Barrier.Lift.Wiring

