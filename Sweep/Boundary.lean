import Sweep.Budget

variable [Wave.Plan]

namespace Sweep
open CoefficientTwoPrecision

theorem reserve {r D n R : ℕ} (hr : 18377≤R) (fit : R≤r) (width : D≤r) (size : Growth r n) :
    origin n R + used n R D r ≤ tailStart n := by
  let U := used n R D r
  have pos : 0<R := by omega
  have u : 4*R*U≤n := calc
    _ ≤ 4*R*(steps n R r*(r*(r+r))) := by dsimp only [U,used]; gcongr
    _ = steps n R r*(8*r^2*R) := by ring
    _ ≤ n := Nat.div_mul_le_self _ _
  have depth := size.fixed
  have big : (6400*R)^2≤n := by
    rw [mul_pow]
    exact (Nat.mul_le_mul (show 6400^2 ≤ 2^385 by decide) ((Nat.pow_le_pow_left fit 2).trans
      (Nat.pow_le_pow_right (by omega) (show 2≤3 by decide)))).trans depth
  have hn : 64≤n := by
    have one := Nat.one_le_pow 3 r (by omega)
    omega
  have len := binaryLength_square_le n hn
  have prod : 6400*R*binaryLength n≤n := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
    rw [mul_pow,sq n]; exact Nat.mul_le_mul big len
  have lengthPos : 1≤binaryLength n := by simp [binaryLength]
  have save : 160*R*(tailLength n)≤n := by
    dsimp [tailLength]; nlinarith only [prod,Nat.mul_le_mul_left R lengthPos]
  have fits : (U+tailLength n)*(100*R)≤51*n := by nlinarith only [u,save]
  have rem := (Nat.le_div_iff_mul_le (by positivity : 0<100*R)).mpr fits
  change origin n R+U≤tailStart n
  have arithmetic (s t q k : Nat) (rem : s+t≤q) (cap : q≤k) : k-q+s≤k-t := by omega
  exact arithmetic U (tailLength n) (51*n/(100*R)) n rem (Nat.div_le_of_le_mul
    (by nlinarith [Nat.mul_le_mul_left n hr]))

end Sweep
