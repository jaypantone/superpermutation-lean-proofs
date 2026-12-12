import Arrow.Action
import Quantitative.BatchTime

namespace Arrow
open CoefficientTwoPrecision FiniteRoles BatchPrefixes BatchTime
variable {M k : ℕ} {C : Type}

namespace Clock
variable (hk : Sized k) (c : Clock (k+1) M)

def slow (c : Clock (k+1) M) (t : ℕ) : Bool := decide (c.phase (t+1)=c.phase t+1)

theorem tick (t : ℕ) (ht : t<M) : c.phase (t+1)=c.phase t+speed (c.slow t) := by
  rcases c.jump t ht with eq|eq
  · simp [slow,eq,speed]
  · simp [slow,eq,speed]

def part (hk : Sized k) (c : Clock (k+1) M) (t : ℕ) :=
  ((List.range t).map fun i => order hk (c.slow i)).flatten

def batches (hk : Sized k) (c : Clock (k+1) M) :=
  (List.range M).map fun i => order hk (c.slow i)

def word (hk : Sized k) (c : Clock (k+1) M) := (batches hk c).flatten

theorem next (t : ℕ) :
    part hk c (t+1) = part hk c t ++ order hk (c.slow t) := by
  simp [part,List.range_succ]

theorem orders : ∀ o ∈ batches hk c, o.Perm (List.finRange k) := by
  intro o mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  apply perm

@[simp] theorem count (t : ℕ) (i : Fin k) : (part hk c t).count i=t := by
  induction t with
  | zero => simp [part]
  | succ t ih =>
    rw [next,List.count_append,ih,(perm hk (c.slow t)).count_eq,
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange i)]

@[simp] theorem length_batches : (batches hk c).length=M := by simp [batches]

@[simp] theorem length_part (t : ℕ) : (part hk c t).length=t*k := by
  induction t with
  | zero => simp [part]
  | succ t ih => rw [next,List.length_append,ih,length_order,Nat.succ_mul]

@[simp] theorem length : (word hk c).length=M*k := length_part hk c M

theorem advance (A : Role k ≃ C) (t : ℕ) (ht : t≤M) :
    FiniteRoles.execute (part hk c t) (state A (c.phase 0))=state A (c.phase t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [next,ActualInterval.finite_execute_append,ih (by omega),full_label,c.tick t ht,Nat.cast_add]

theorem complete (A : Role k ≃ C) :
    FiniteRoles.execute (word hk c) (state A (c.phase 0))=state A (c.phase 0) := by
  exact (advance hk c A M le_rfl).trans (by rw [c.cyclic])

theorem partial_split (n : ℕ) (hn : n<(word hk c).length) :
    (word hk c).take n=part hk c (n/k)++(order hk (c.slow (n/k))).take (n%k) := by
  have pos : 0<k := lt_of_lt_of_le (by decide : 0<13) hk.big
  have b := batch_time_lt pos _ (orders hk c) (length_batches hk c) n hn
  have tail (t j : ℕ) (h : t≤j) : ∃ s, part hk c j=part hk c t++s := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ j hj ih =>
      obtain ⟨s,e⟩ := ih
      exact ⟨s++_,by rw [next,e,List.append_assoc]⟩
  obtain ⟨s,h⟩ := tail (n/k+1) M b
  change word hk c=_ at h
  rw [next,List.append_assoc] at h
  have split : n=(part hk c (n/k)).length+n%k := by rw [length_part]; exact (Nat.div_add_mod' n k).symm
  conv_lhs => rw [split, h,List.take_length_add_append]
  rw [List.take_append_of_le_length (by rw [length_order]; exact (Nat.mod_lt n pos).le :
    n%k≤(order hk (c.slow (n/k))).length)]

theorem mask (n : ℕ) (hn : n<(word hk c).length) (i : Fin k) :
    prefixPhases (batches hk c) n i=decide (visit k (c.slow (n/k)) i.val < n%k) := by
  unfold prefixPhases
  change decide ((List.take n (word hk c)).count i=n/k+1)=_
  have nd := (perm hk (c.slow (n/k))).nodup_iff.mpr (List.nodup_finRange k)
  rw [partial_split hk c n hn,List.count_append,count,
    (nd.sublist (List.take_sublist ..)).count]
  simp [seen]

theorem position (A : Role k ≃ C) (n : ℕ) (hn : n<(word hk c).length) (i : Fin k) :
    let rise := (prefixPhases (batches hk c) n i).toNat
    pos A (FiniteRoles.execute ((word hk c).take n) (state A (c.phase 0)) (some i))+
        (c.phase (n/k+rise):ZMod (k+1))=coord (some i) := by
  have kp : 0<k := lt_of_lt_of_le (by decide : 0<13) hk.big
  have time := batch_time_lt kp _ (orders hk c) (length_batches hk c) n hn
  have h := (partial_label hk A (c.phase (n/k)) (c.slow (n/k)) (n%k) (Nat.mod_lt n kp).le).2 i
  dsimp only
  rw [partial_split hk c n hn,ActualInterval.finite_execute_append,advance hk c _ _ time.le,mask hk c n hn]
  by_cases yes : visit k (c.slow (n/k)) i.val < n%k
  · rw [ite_eq_left yes,add_assoc] at h
    rw [decide_eq_true yes, Bool.toNat_true,c.tick _ time,Nat.cast_add]
    exact h
  · rw [ite_eq_right yes,add_zero] at h
    rw [decide_eq_false yes,Bool.toNat_false,Nat.add_zero (n/k)]; exact h

end Clock
end Arrow
