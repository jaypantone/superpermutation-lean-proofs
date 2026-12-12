import Arrow.Descent

variable [Wave.Plan]

namespace Arrow
open Finset CoefficientTwoPrecision TraceSteps Radius
variable {k M : ℕ}

/-- A normal batch has no internal resets. A fast batch has two. -/
def breaks (k : ℕ) (b : Bool) (m : ℕ) :=
  if b then 0 else (if k/3<m then 1 else 0) + (if 2*(k/3)+1<m then 1 else 0)

theorem runs (hk : Sized k) (b : Bool) (m : ℕ) (lo : 0<m) (hi : m<k) :
    (target hk b ⟨m-1,by omega⟩ < target hk b ⟨m,hi⟩ ∧ breaks k b m≤breaks k b (m+1)) ∨
    breaks k b m+1≤breaks k b (m+1) := by
  cases b <;> simp only [Fin.lt_def,target,index,breaks,Bool.false_eq_true,ite_false,ite_true] <;>
    (try split_ifs) <;> omega

theorem total (hk : Sized k) (b : Bool) (H : ℕ) (s : ℕ → ℕ) (w : Fin k → ℕ)
    (initial : ℕ) (start : w (target hk b ⟨0,by have := hk.big; omega⟩)≤s 0+initial)
    (up : ∀ (m : ℕ) (lo : 0<m) (hi : m<k),
      let r := target hk b ⟨m-1,by omega⟩
      let v := target hk b ⟨m,hi⟩
      w v≤s m+w r ∧ (r<v → H+w v≤s m+w r)) :
    k*H+w (target hk b ⟨k-1,by have := hk.big; omega⟩) ≤
      (∑ i∈range k, s i)+initial+speed b*H := by
  have big := hk.big
  have partial_bound (m : ℕ) (lo : 0<m) (hi : m≤k) :
      m*H + w (target hk b ⟨m-1,by omega⟩) ≤
        (∑ i∈range m, s i)+initial+(1+breaks k b m)*H := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : m=0
      · subst m
        change 1*H+w (target hk b ⟨0,by omega⟩) ≤ (∑ i∈range 1, s i)+initial+(1+breaks k b 1)*H
        rw [sum_range_one,Nat.one_mul,Nat.add_mul,Nat.one_mul]
        omega
      have pos : 0<m := by omega
      have prior := ih pos (by omega)
      rw [sum_range_succ,Nat.succ_mul]
      change m*H+H+w (target hk b ⟨m,hi⟩)≤_
      obtain ⟨first,rising⟩ := up m pos hi
      rcases runs hk b m pos hi with ⟨inc,no⟩|reset
      · have step := rising inc
        have cap := Nat.mul_le_mul_right H (show 1+breaks k b m ≤ 1+breaks k b (m+1) by omega)
        omega
      · have cap := Nat.mul_le_mul_right H (show 1+breaks k b m+1≤1+breaks k b (m+1) by omega)
        rw [Nat.succ_mul] at cap
        omega
  have h := partial_bound k (by omega) le_rfl
  have lim : 1+breaks k b k≤speed b := by cases b <;> simp [breaks,speed]; split_ifs <;> omega
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right H lim) _)

theorem thrift (p : Clock (k+1) M) (u : ℕ) (a : Pace (k+1) M)
    (ok : Follows a u p) : 25*(1+p.phase M) ≤ 25*p.phase 0+26*M := by
  have pos := a.pos
  have ud : 192 ≤ delays := (by decide : 192 ≤ 2^192).trans Wave.ud
  have wp : 128*delays ≤ width (k+1) := by
    change 128*delays ≤ 32*delays^2
    nlinarith
  have end_ := a.span (a.count-1)
  rw [Nat.sub_add_cancel pos,a.ends] at end_
  have first := a.span 0
  rw [a.zero] at first
  have area (j : ℕ) : j*width (k+1) ≤ a.start j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right ih _).trans (a.span j).1
  have money := area a.count; rw [a.ends] at money
  have cover : a.start (a.count-1)≤M-1 ∧ M-1<M := by omega
  obtain ⟨e,le,E⟩ := ok (M-1) cover.2 (a.count-1) (by omega) cover.1 (by rw [Nat.sub_add_cancel pos,a.ends]; exact cover.2)
  obtain ⟨f,lf,F⟩ := ok 0 (by omega) 0 pos a.zero.le (by omega)
  rw [p.last,E,F]
  have s := Nat.mul_le_mul_left a.count wp
  have sp := Nat.mul_le_mul_right delays (show 1 ≤ a.count from pos)
  have led := Nat.mul_le_mul_right delays (show a.count-1 ≤ a.count by omega)
  have bal : (a.count-1)*delays+delays=a.count*delays := by rw [←Nat.succ_mul, show (a.count-1).succ=a.count by omega]
  rw [Nat.mul_left_comm] at s
  omega

theorem group_sum (p : Clock (k+1) M) (u : ℕ) (a : Pace (k+1) M) (ok : Follows a u p)
    (hk : Sized k) (s : List ℕ) (len : s.length=M*k) (carry : ℕ → ℕ)
    (init : carry 0=M+k)
    (per : ∀ t, t<M → k*(M+k)+carry (t+1) ≤
      (∑ i∈range k, movesAt s (t*k+i))+carry t+speed (p.slow t)*(M+k)) :
    25*(k-1)*M^2 ≤ 25*s.sum+M^2 := by
  let H := M+k
  have sum (n : ℕ) (hn : n≤s.length) :
      ∑ i∈range n, movesAt s i=(s.take n).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih (by omega),List.take_succ_eq_append_getElem hn,List.sum_append]
      simp [movesAt,List.getElem?_eq_getElem hn]
  have groups (t : ℕ) (ht : t≤M) :
      (t*k)*H+carry t+p.phase 0*H ≤
        (∑ i∈range (t*k), movesAt s i)+(1+p.phase t)*H := by
    induction t with
    | zero => simp [init,H,Nat.add_mul]
    | succ t ih =>
      have step := per t ht
      change k*H+carry (t+1)≤_+_+_*H at step
      rw [Nat.succ_mul,sum_range_add,p.tick t ht,← Nat.add_assoc,Nat.add_mul (1+p.phase t),Nat.add_mul (t*k)]
      have := ih (by omega)
      omega
  have g := groups M le_rfl
  rw [sum _ len.symm.le,List.take_of_length_le len.le] at g
  have budget := Nat.mul_le_mul_right H (thrift p u a ok)
  let R := (25*k-26)*M
  have big := hk.big
  have eq : R+26*M=25*k*M := by unfold R; rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have z : R*H≤25*s.sum := by
    nlinarith only [congrArg (·*H) eq, g,budget,Nat.zero_le (carry M)]
  have eq' : 25*(k-1)*M^2=R*M+M^2 := by
    have e : 25*(k-1)*M=R+M := by rw [Nat.mul_sub, Nat.mul_one,Nat.sub_mul]; omega
    rw [sq,← Nat.mul_assoc,e]; ring
  rw [eq']
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left R (show M≤H by unfold H; omega)).trans z) _

end Arrow
