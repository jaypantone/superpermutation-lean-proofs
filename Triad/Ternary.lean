import Triad.PrintFilm

/-! Unbounded ternary streams, so that each digit map is injective
before imposing the lengths of the physical fields. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096

def short (x : Stream) (n : ℕ) := ∀ k, n≤k → x k=0

def trits (x : ℕ) : Stream := fun i => ↑(x/3^i)

theorem fits {x n : ℕ} (h : x<3^n) : short (trits x) n := by
  intro i t
  have l := h.trans_le (Nat.pow_le_pow_right (by decide : 0<3) t)
  rw [trits,Nat.div_eq_of_lt l,Nat.cast_zero]

@[simp] theorem trits_zero : trits 0=0 := by funext i;simp [trits]

theorem chunks_unique {a x y n : ℕ} (lx : x<a^n) (ly : y<a^n)
    (e : ∀ i, x/a^i%a=y/a^i%a) : x=y := by
  induction n generalizing x y with
  | zero => simp only [pow_zero] at lx ly;omega
  | succ n ih =>
    have eq : x%a=y%a := by simpa using e 0
    rw [pow_succ'] at lx ly
    have d := ih (x:=x/a) (y:=y/a) (Nat.div_lt_of_lt_mul lx) (Nat.div_lt_of_lt_mul ly)
      (by intro i;rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←pow_succ'];exact e _)
    rw [← Nat.mod_add_div x a,← Nat.mod_add_div y a,eq,d]

theorem trits_inj : Function.Injective trits := by
  intro x y e
  have b : x+y<2^(x+y) := Nat.lt_two_pow_self
  have t := b.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) (x+y))
  apply chunks_unique (a:=3) (n:=x+y) (by omega) (by omega)
  intro i
  have r := congrArg ZMod.val (congrFun e i)
  simpa only [trits,ZMod.val_natCast] using r

def signCode (_p : Phase) (old : Stream) (s : Signature) : Stream := fun i =>
  if i=0 then s.lamp else if (i-1)%3=0 then old ((i-1)/3)
  else if (i-1)%3=1 then trits s.count ((i-1)/3) else trits s.terminal ((i-1)/3)

theorem sign_inj (p : Phase) (x y : Stream) (u v : Signature)
    (e : signCode p x u=signCode p y v) : x=y ∧ u=v := by
  have at' (i r : ℕ) := congrFun e (r+3*i+1)
  obtain ⟨a,b,l⟩ := u
  obtain ⟨c,d,k⟩ := v
  have read (i r : ℕ) (t : r<3) :
      (if r=0 then x i else if r=1 then trits a i else trits b i)=
      (if r=0 then y i else if r=1 then trits c i else trits d i) := by
    simpa only [signCode,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t,Nat.add_mul_div_left _ _ (by decide : 0<3),
      Nat.div_eq_of_lt t,Nat.zero_add] using at' i r
  have h : l=k := congrFun e 0
  have s : a=c := trits_inj (funext fun i => read i 1 (by decide))
  have t : b=d := trits_inj (funext fun i => read i 2 (by decide))
  exact ⟨funext fun i => read i 0 (by decide),by rw [h,s,t]⟩

theorem sign_fits {p : Phase} {x : Stream} {s : Signature} {n : ℕ}
    (h : short x n) (a : s.count<3^n) (b : s.terminal<3^n) :
    short (signCode p x s) (3*n+1) := by
  intro i l
  have t : n≤(i-1)/3 := by omega
  simp only [signCode,ite_eq_right (show i≠0 by omega),h _ t,fits a _ t,fits b _ t,ite_self]

end
end Barrier.Lift.Wiring

