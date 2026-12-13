import Triad.TrackReady

/-! Integral track lengths and a uniform bound on their sum. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {n i j g S L A T D t M : ℕ} {q : ℝ}

def divisor (L i : ℕ) := L*(i+1)^2
def amount (n L i : ℕ) := n/divisor L i
def spent (n L T : ℕ) := ∑ i∈range T, amount n L i

theorem spent_succ (n L i : ℕ) :
    spent n L (i+1)=spent n L i+amount n L i := sum_range_succ _ _

theorem spent_mono (n L : ℕ) : Monotone (spent n L) :=
  monotone_nat_of_le_succ (fun i => by rw [spent_succ];omega)

theorem pay_label (n L i : ℕ) :
    L*amount n L i*(i+1)*(i+2)≤2*n := by
  have v : L*(i+1)^2*amount n L i≤n := Nat.mul_div_le n _
  calc
    _ ≤ L*amount n L i*(i+1)*(2*(i+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(L*(i+1)^2*amount n L i) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ v

theorem spent_precise (n L T : ℕ) :
    L*spent n L T*(T+1)≤2*n*T := by
  induction T with
  | zero => simp [spent]
  | succ i ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [spent_succ]
    have u := Nat.mul_le_mul_right (i+2) ih
    have a := Nat.add_le_add u (pay_label n L i)
    apply le_trans _ (a.trans ?_) <;> exact le_of_eq (by simp only [Nat.succ_eq_add_one];ring)

theorem spent_le (n L T : ℕ) : L*spent n L T≤2*n :=
  Nat.le_of_mul_le_mul_right ((spent_precise n L T).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))) (Nat.succ_pos T)

theorem reserve_le (p : 100≤L) (n T : ℕ) : 98*n≤100*(n-spent n L T) := by
  have q := (Nat.mul_le_mul_right _ p).trans (spent_le n L T)
  omega

theorem enough_anchors (p : 100≤L) (u : 2≤n) (T : ℕ) : spent n L T<n := by
  have := reserve_le p n T
  omega

theorem spend_share (h : 0<divisor L i) (v : 4*divisor L i^2≤n) :
    n≤2*L*(i+1)^2*amount n L i := by
  have t := Nat.lt_div_mul_add (a:=n) h
  have e : divisor L i≤divisor L i^2 := by
    rw [pow_two];exact Nat.le_mul_of_pos_left _ h
  rw [mul_assoc 2 L,amount]
  change n≤2*divisor L i*(n/divisor L i)
  rw [mul_assoc,Nat.mul_comm (divisor L i)]
  omega

theorem resident_square (h : 0<divisor L i) (v : 4*divisor L i^2≤n) (a : 2≤n) :
    n≤amount n L i^2 := by
  have q := Nat.pow_le_pow_left (spend_share h v) 2
  have w : n*n≤n*amount n L i^2 := by
    calc
      _ = n^2 := (sq _).symm
      _ ≤ _ := q
      _ = 4*divisor L i^2*amount n L i^2 := by unfold divisor;ring
      _ ≤ _ := Nat.mul_le_mul_right _ v
  exact Nat.le_of_mul_le_mul_left w (by omega)

end
end Barrier.Lift.Growth

