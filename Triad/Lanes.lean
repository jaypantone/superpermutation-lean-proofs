import Triad.Chunks

/-! Two signature streams, four records, and four receipts. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096

def trimmed (n : ℕ) (x : Fields) := ∀ i, n≤ i → x i=0

def lanes (x y z : Fields) (a : ℕ) :=
  if a<2 then x a else if a<6 then y (a-2) else z (a-6)

def weave (x y z : Fields) : Stream := fun i => lanes x y z (i%10) (i/10)

variable {x y z u v w : Fields} {n i : ℕ}

theorem trimmed.sub (h : trimmed n x) (g : trimmed n y) : trimmed n (x-y) := by
  intro a l
  rw [Pi.sub_apply,h a l,g a l,sub_self]

theorem weave_sub (x y z u v w : Fields) :
    weave x y z-weave u v w=weave (x-u) (y-v) (z-w) := by
  funext i
  simp only [weave,lanes,Pi.sub_apply]
  split_ifs <;> rfl

theorem weave_read (e : weave x y z=weave u v w) (a : ℕ) (l : a<10) :
    lanes x y z a=lanes u v w a := by
  funext i
  have t := congrFun e (a+10*i)
  simpa only [weave,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by decide : 0<10),Nat.div_eq_of_lt l,Nat.zero_add] using t

theorem unweave (a : trimmed 2 x) (b : trimmed 4 y) (c : trimmed 4 z)
    (d : trimmed 2 u) (f : trimmed 4 v) (g : trimmed 4 w) (e : weave x y z=weave u v w) :
    x=u ∧ y=v ∧ z=w := by
  refine ⟨?_,?_,?_⟩
  · funext i
    by_cases t : i<2
    · simpa only [lanes,ite_eq_left t] using weave_read e i (by omega)
    rw [a _ (by omega),d _ (by omega)]
  · funext i
    by_cases t : i<4
    · simpa only [lanes,ite_eq_right (by omega : ¬i+2<2),ite_eq_left (by omega : i+2<6),
        Nat.add_sub_cancel] using weave_read e (i+2) (by omega)
    rw [b _ (by omega),f _ (by omega)]
  funext i
  by_cases t : i<4
  · simpa only [lanes,ite_eq_right (by omega : ¬i+6<2),ite_eq_right (by omega : ¬i+6<6),
      Nat.add_sub_cancel] using weave_read e (i+6) (by omega)
  rw [c _ (by omega),g _ (by omega)]

theorem short_weave (a : ∀ i, short (x i) n) (b : ∀ i, short (y i) n)
    (c : ∀ i, short (z i) n) : short (weave x y z) (10*n) := by
  intro i l
  have h : n≤ i/10 := by omega
  unfold weave lanes
  split_ifs
  · exact a _ _ h
  · exact b _ _ h
  exact c _ _ h

end
end Barrier.Lift.Wiring

