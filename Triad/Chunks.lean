import Triad.Ternary

/-! Counter words have a difference determined by the single
chunk and carry visible at the earlier cut of the commit. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Clock
abbrev Fields := ℕ → Stream
def counter (c : Config) (x : ℕ) : Fields := fun i => trits (chunk c.A (c.A^i) x)

variable {x y A i j v : ℕ} {c : Config}

theorem counter_inj (a : x<c.A^c.k) (b : y<c.A^c.k) (e : counter c x=counter c y) : x=y :=
  chunks_unique a b fun i => trits_inj (congrFun e i)

theorem low_chunk (pos : 0<A) (x i : ℕ) : chunk A (A^i) x=x%(A^(i+1))/A^i := by
  rw [pow_succ,Nat.mod_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos pos),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos pos)),Nat.zero_add]
  rfl

theorem other_chunk (pos : 0<A) (h : i≠j) (t : v<A) :
    chunk A (A^i) (change A (A^j) x v)=chunk A (A^i) x := by
  rcases lt_or_gt_of_ne h with e|e
  · have d := pow_dvd_pow A (show i+1≤j by omega)
    rw [low_chunk pos,low_chunk pos,← Nat.mod_mod_of_dvd _ d,change_low,Nat.mod_mod_of_dvd _ d]
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (show j+1≤ i by omega)
  rw [chunk,chunk,w,pow_add,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul x,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul x,change_high (Nat.pow_pos pos),
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt t,Nat.zero_add]

theorem equal_change (pos : 0<A) (e : chunk A (A^j) x=chunk A (A^j) y) (h : v<A) :
    ∀ i, trits (chunk A (A^i) (change A (A^j) x v))-trits (chunk A (A^i) x) =
      trits (chunk A (A^i) (change A (A^j) y v))-trits (chunk A (A^i) y) := by
  intro i
  by_cases d : i=j
  · subst i
    rw [chunk_change (Nat.pow_pos pos) _ _ h,chunk_change (Nat.pow_pos pos) _ _ h,e]
  rw [other_chunk pos d h,other_chunk pos d h,sub_self,sub_self]

theorem counter_diff {l r : Trit} (e : c.mark i x l=c.mark i y r) :
    counter c (forward c.A i x)-counter c x=counter c (forward c.A i y)-counter c y := by
  by_cases t : commit i
  · simp only [Config.mark,signature,ite_eq_left t,Signature.mk.injEq] at e
    rw [forward,forward,ite_eq_left t,ite_eq_left t,Clock.add,Clock.add,e.1,e.2.1]
    exact funext (equal_change c.pos e.1 (Nat.mod_lt _ c.pos))
  rw [forward,forward,ite_eq_right t,ite_eq_right t,sub_self,sub_self]

end
end Barrier.Lift.Wiring

