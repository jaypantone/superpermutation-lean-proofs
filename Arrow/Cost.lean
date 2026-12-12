import Arrow.Charge
import Arrow.Source

variable [Wave.Plan]

namespace Arrow
open CoefficientTwoPrecision
open SuperpermutationUpperBound LiteralSchedule TargetTrace TraceSteps RobustMatching BatchSafety
variable {k M : ℕ} {α : Type} [NeZero M]

theorem address (hk : Sized k) (p : Clock (k+1) M) (t i : ℕ) (ht : t<M) (hi : i<k) :
    t*k+i < (p.word hk).length := by
  have h := Nat.mul_le_mul_right k (show t+1≤M from ht)
  rw [Nat.succ_mul] at h; rw [Clock.length]; omega

theorem lookup (hk : Sized k) (p : Clock (k+1) M) (t i : ℕ) (ht : t<M) (hi : i<k) :
    (p.word hk)[t*k+i]'(address hk p t i ht hi)=target hk (p.slow t) ⟨i,hi⟩ := by
  have h := address hk p t i ht hi
  have endstep (z : ℕ) (hz : t+1≤z) : ∃ rest, Clock.part hk p z =
      Clock.part hk p t ++ (order hk (p.slow t)++rest) := by
    induction z,hz using Nat.le_induction with
    | base => exact ⟨[],by rw [Clock.next,List.append_nil]⟩
    | succ z _ ih =>
      obtain ⟨s,e⟩ := ih
      exact ⟨s++_,by rw [Clock.next,e,List.append_assoc,List.append_assoc]⟩
  obtain ⟨rest,eq⟩ := endstep M ht
  change p.word hk=_ at eq
  rw [List.getElem_of_eq eq]
  rw [List.getElem_append_right (by rw [Clock.length_part]; omega)]
  simp only [Clock.length_part,Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by rw [length_order]; exact hi)]
  simp [order]

theorem cost [DecidableEq α] (Mbig : 4≤M) (hk : Sized k)
    (q : Fin k → Fin M) (hmono : StrictMono q)
    (robust : Wide (fun i => cutValue (q i))) (hz : q ⟨0, by have := hk.big; omega⟩ = 0)
    (bg : Fin M → α) (p : Clock (k+1) M) (labels : Option Nat → α)
    (gap : Nat) (s : List Nat) (fg : Nat)
    (tr : Trace (by omega) bg (p.word hk) labels (fun i => q i.rev) gap s fg)
    (nd : (renderedBase bg labels (fun i => q i.rev) gap).Nodup)
    (len : (renderedBase bg labels (fun i => q i.rev) gap).length = M+k+1)
    (z : α) (u : ℕ) (a : Pace (k+1) M) (ok : Follows a u p) :
    25*(k-1)*M^2 ≤ 25*(scheduleRows z s (renderedBase bg labels (fun i => q i.rev) gap)).length+M^2 := by
  have l : s.length=M*k := (trace_length (NeZero.pos M) bg (p.word hk) labels
    (fun i => q i.rev) gap s fg tr).trans (p.length hk)
  have kp : 0<k := by have := hk.big; omega
  rw [scheduleRows_length]
  let carry := fun t : ℕ => if t=0 then M+k else
    location q (target hk (p.slow (t-1)) ⟨k-1,by omega⟩)
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left 25 (Nat.le_add_right s.sum s.length)) _)
  apply group_sum p u a ok hk s l carry (by simp [carry])
  intro t ht
  simp only [carry,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  apply total hk (p.slow t) (M+k) (fun i => movesAt s (t*k+i)) (location q)
  · by_cases zt : t=0
    · simp only [zt,ite_true]; unfold location; omega
    rw [ite_eq_right zt]
    have base : t*k+0=(t-1)*k+(k-1)+1 := by
      rw [Nat.add_zero, Nat.sub_mul,Nat.one_mul]
      have h := Nat.mul_le_mul_right k (show 1≤t by omega)
      omega
    have small : t-1<M := by omega
    have last := address hk p (t-1) (k-1) small (by omega)
    have prev : ((p.word hk).take (t*k+0)).getLast?=
        some (target hk (p.slow (t-1)) ⟨k-1,by omega⟩) := by
      rw [base,List.getLast?_eq_getElem?,List.length_take,min_eq_left last,Nat.add_sub_cancel,List.getElem?_take]
      simp [List.getElem?_eq_getElem last,lookup hk p (t-1) (k-1) small (by omega)]
    exact (descent (by omega) kp q hmono robust hz bg _ (p.orders hk) labels gap s fg tr nd len _
      (address hk p t 0 ht kp) _ _ prev (lookup hk p t 0 ht kp) Mbig).1
  intro m lo hi
  let r := target hk (p.slow t) ⟨m-1,by omega⟩
  have h := address hk p t m ht hi
  have prev : ((p.word hk).take (t*k+m)).getLast?=some r := by
    have prev := address hk p t (m-1) ht (by omega)
    rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left h.le,List.getElem?_take]
    simp [show t*k+m-1=t*k+(m-1) by omega,show t*k+(m-1)<t*k+m by omega,
      List.getElem?_eq_getElem prev,lookup hk p t (m-1) ht (by omega),r]
  exact descent (by omega) kp q hmono robust hz bg _ (p.orders hk) labels gap s fg tr nd len _ h _ _
    prev (lookup hk p t m ht hi) Mbig

end Arrow
