import Arrow.Hazards

variable [Wave.Plan]

namespace Arrow
open Radius Finset Round4.PeriodicRepair
variable {r M : ℕ}

theorem divide (rp : 0<r) (M : ℕ) (big : r*width r ≤ M) :
    ∃ c : ℕ, 0<c ∧ r∣c ∧ c*width r ≤ M ∧ M < (2*width r)*c := by
  let w := width r
  let n := M/(r*w)
  have wp : 0<w := by unfold w width; have := Wave.up; positivity
  have p := Nat.mul_pos rp wp
  have np : 0<n := Nat.div_pos big p
  refine ⟨r*n,Nat.mul_pos rp np,dvd_mul_right ..,?_,?_⟩
  · rw [Nat.mul_right_comm]; exact Nat.mul_div_le .. 
  · have rem : M < (n+1)*(r*w) := Nat.lt_mul_div_succ M p |>.trans_eq (Nat.mul_comm ..)
    have g : n+1≤2*n := by omega
    exact (rem.trans_le (Nat.mul_le_mul_right _ g)).trans_eq (by dsimp only [w]; ring)

theorem spread {c w : ℕ} (cp : 0<c) (lower : c*w ≤ M) (upper : M < (2*w)*c) :
    ∃ f : ℕ → ℕ, f 0=0 ∧ f c=M ∧
      ∀ i, f i+w ≤ f (i+1) ∧ f (i+1) ≤ f i+2*w := by
  let s := M/c
  let b := M%c
  have sc : w ≤ s := (Nat.le_div_iff_mul_le cp).mpr (by rw [Nat.mul_comm]; exact lower)
  have sb : s < 2*w := (Nat.div_lt_iff_lt_mul cp).mpr upper
  have bc : b < c := Nat.mod_lt M cp
  refine ⟨fun i => i*s+min i b,by simp,?_,?_⟩
  · dsimp only; rw [min_eq_right bc.le]; exact Nat.div_add_mod M c
  · intro i
    simp only [Nat.succ_mul]
    omega


/-- A common subdivision, with no distinguished block boundary. -/
structure Pace (r M : ℕ) where
  count : ℕ
  start : ℕ → ℕ
  pos : 0<count
  multiple : r∣count
  zero : start 0=0
  ends : start count=M
  span : ∀ i, start i+width r ≤ start (i+1) ∧ start (i+1) ≤ start i+2*width r

namespace Pace
variable (a : Pace r M)

theorem build (rp : 0<r) (big : r*width r ≤ M) : Nonempty (Pace r M) := by
  obtain ⟨c,p,d,lo,hi⟩ := divide rp M big
  obtain ⟨f,z,e,s⟩ := spread p lo hi
  exact ⟨⟨c,f,p,d,z,e,s⟩⟩

theorem strict : StrictMono a.start := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := (a.span i).1
  have wp : 0 < width r := by unfold width; have := Wave.up; positivity
  omega

theorem inside (t : ℕ) (ht : t<M) :
    ∃ i : ℕ, i<a.count ∧ a.start i≤t ∧ t<a.start (i+1) := by
  have ex : ∃ j, t < a.start j := ⟨a.count,by rw [a.ends]; exact ht⟩
  let j := Nat.find ex
  have pos : 0<j := by
    have h : t < a.start j := Nat.find_spec ex
    by_contra! bad; rw [show j=0 by omega,a.zero] at h; omega
  have le : j≤a.count := Nat.find_min' ex (by rw [a.ends]; exact ht)
  refine ⟨j-1,by omega,le_of_not_gt (Nat.find_min ex (by show j-1<j; omega)),?_⟩
  rw [show j-1+1=j by omega]
  exact Nat.find_spec ex

/-- Boundary choices are cyclic. At a join, at most one value is
forbidden for each event in each of the two adjacent blocks. -/
theorem offsets (S : ℕ → Finset ℕ) (small : ∀ i, (S i).card ≤ allowance) :
    ∃ p : ℕ → ℕ, (∀ i, p i<delays) ∧ p a.count=p 0 ∧
      ∀ i, i<a.count → p i ∉ S i ∧ delays+p (i+1) ∉ S i := by
  let prev := fun i => if i=0 then a.count-1 else i-1
  have exists_good (i : ℕ) : ∃ t : ℕ, t<delays ∧ t∉ S i ∧ delays+t∉ S (prev i) := by
    let E := S i ∪ ((S (prev i)).image (fun t => t-delays))
    have size : E.card ≤ allowance+allowance :=
      (card_union_le ..).trans (Nat.add_le_add (small _) (card_image_le.trans (small _)))
    obtain ⟨t,h,no⟩ := exists_mem_notMem_of_card_lt_card
      (show E.card<(range delays).card by rw [card_range]; exact size.trans_lt (by have h : 64*allowance < delays := Wave.err; omega))
    refine ⟨t,mem_range.mp h,fun h => no (mem_union_left _ h),?_⟩
    intro h
    exact no (mem_union_right _ (mem_image.mpr ⟨_,h,by omega⟩))
  choose f sm first last using exists_good
  let p := fun i => if i=a.count then f 0 else f i
  refine ⟨p,by intro i; unfold p; split <;> apply sm,?_,?_⟩
  · simp [p]
  intro i hi
  constructor
  · simpa [p,hi.ne] using first i
  · by_cases e : i+1=a.count
    · have last0 := last 0
      rw [show prev 0=i by simp [prev,← e]] at last0
      simpa [p,e] using last0
    · simpa [p,prev,e] using last (i+1)

end Pace
end Arrow
