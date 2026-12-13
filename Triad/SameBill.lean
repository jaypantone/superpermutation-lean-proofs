import Triad.Recognize

/-! Transferring the ledger equations across an arbitrary equality
of physical differences. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

theorem logs_period (x : Copies) (e : i=j%64) : x.logs i=x.logs j := by
  funext k
  rw [Copies.logs,Copies.logs,show (i+3)%4=(j+3)%4 by omega,show (i+2)%4=(j+2)%4 by omega]

theorem stubs_period (x : Copies) (e : i=j%64) : x.receipts i=x.receipts j := by
  funext k
  rw [Copies.receipts,Copies.receipts,show (i+1)%4=(j+1)%4 by omega]

theorem bill_iff (t : Next X Y) :
    Apply X.time X.log Y.log w ↔
    records Y-records X=w.page.logs X.time ∧ stubs Y-stubs X=w.page.receipts X.time ∧
    Y.log.R-X.log.R=deposit (X.time+62) w.page.retire w.amount := by
  unfold records stubs
  rw [logs_period _ t.time,stubs_period _ t.time]
  simp only [sub_eq_iff_eq_add']
  constructor
  · intro h
    exact ⟨funext h.slots.logs,funext h.slots.receipts,h.file⟩
  rintro ⟨l,s,f⟩
  exact ⟨⟨congrFun l,congrFun s⟩,f⟩

theorem SameStep.paid (e : SameStep c X Y V W) (t : Next V W)
    (r : Apply V.time V.log W.log w) (x : X.time=V.time) (y : Y.time=W.time) :
    Apply X.time X.log Y.log w := by
  have s := (bill_iff t).mp r
  have h : Y.time=(X.time+1)%64 := by rw [x,y,t.time]
  refine ⟨⟨?_,?_⟩,?_⟩
  · have u := e.logs.trans s.1
    unfold records at u
    rw [logs_period _ h,←x,sub_eq_iff_eq_add'] at u
    exact fun i => congrFun u i
  · have u := e.receipts.trans s.2.1
    unfold stubs at u
    rw [stubs_period _ h,←x,sub_eq_iff_eq_add'] at u
    exact fun i => congrFun u i
  rw [x]
  exact sub_eq_iff_eq_add'.mp (e.file.trans s.2.2)

theorem moved_times {x : Badge.Good A X} {y : Badge.Good A Y}
    (a : Badge.Good A V)
    (m : Moved x y V W signCode) (t : Next V W) : X.time=V.time ∧ Y.time=W.time := by
  have l : X.time%64=V.time%64 := congrArg Prod.fst m.headers.1
  have r : Y.time%64=(V.time+1)%64 := congrArg Prod.fst m.headers.2
  rw [Nat.mod_eq_of_lt x.time,Nat.mod_eq_of_lt a.time] at l
  rw [Nat.mod_eq_of_lt y.time,←t.time] at r
  exact ⟨l,r⟩

end
end Barrier.Lift.Wiring

