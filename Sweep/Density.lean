import Round4.InventoryPrice
import Quantitative.CountingRatios

/-! Adapted from Pantone, Round4.InventoryPrice. Here D represents the effective line count. -/
namespace Sweep
set_option exponentiation.threshold 5000
open Round4.PeriodicRepair
open CoefficientTwoPrecision SourceUniverse
variable {m M G r d D N rows charge circles : Nat}

private theorem rising_split (m G r : Nat) : risingCount m (G+r)=risingCount m G*risingCount (m+G) r := by
  induction r with
  | zero => simp [risingCount]
  | succ r ih => rw [Nat.add_succ,risingCount,ih,risingCount,Nat.add_assoc,Nat.mul_assoc]

/-- The cardinality and row estimates for an actual inventory imply
the first inequality of (8), with the integer denominator of the width
constructor. This uses the rising product at M, where only r factors
are involved. -/
theorem density (hr : 4096≤r) (size : d+3=r) (st : m+G=M)
    (deep : 1000*r^2≤M) (overhead : 99*M≤100*m)
    (stock : D*risingCount m G*(r-1)*M^d≤(224*2^1105*2*2)*r^2*N)
    (floor : N*(25*(r-2)-1)*M^2≤25*rows) :
    D*risingCount m (G+r)≤2^1180*m*rows := by
  have rp : 0<r := by omega
  have Mp : 0<M := by nlinarith [sq_pos_of_pos rp]
  have enough := CountingRatios.rising_bounds M r Mp (by omega)
  have high : (risingCount M r:ℚ)≤1.01*(M:ℚ)^r := by
    have h := (div_le_iff₀ (by positivity : (0:ℚ)<(M:ℚ)^r)).mp enough.2
    apply h.trans; apply mul_le_mul_of_nonneg_right _ (by positivity)
    have z : (r:ℚ)^2/M≤0.01 := by
      rw [div_le_iff₀ (by positivity)]; have z' : 100*(r:ℚ)^2≤M := by exact_mod_cast (show 100*r^2≤M by omega)
      linarith
    linarith
  have prod : 99*risingCount M r≤100*M^r := by
    have z : 99*(risingCount M r:ℚ)≤100*(M:ℚ)^r := by nlinarith only [high,show 0≤(M:ℚ)^r by positivity]
    exact_mod_cast z
  have roles : 99*25*r^2≤100*((r-1)*(25*(r-2)-1)) := by
    have a : r-1+1=r := by omega
    have b : r-2+2=r := by omega
    have c : 25*(r-2)-1+1=25*(r-2) := by omega
    zify at a b c hr ⊢
    push_cast at *
    nlinarith [sq_nonneg ((r:ℤ)-4096)]
  let P := risingCount m G
  have factors := Nat.mul_le_mul (Nat.mul_le_mul prod overhead) (Nat.mul_le_mul roles (le_refl (D*P)))
  have power : M^r=M^d*M^2*M := by rw [← size,pow_add]; ring
  rw [power] at factors
  have supply := Nat.mul_le_mul_right ((100^3)*m*(25*(r-2)-1)*M^2) stock
  have mass := Nat.mul_le_mul_left (100^3*m*((224*2^1105*2*2)*r^2)) floor
  have eqs : 99^3*25*r^2*M*(D*P*risingCount M r)≤100^3*M*m*(25*(r-2)-1)*M^2*(D*P*(r-1)*M^d) := by
    convert factors using 1 <;> ring
  have eqt := Nat.mul_le_mul_left M supply
  have summed : 99^3*25*r^2*M*(D*P*risingCount M r)≤100^3*M*m*((224*2^1105*2*2)*r^2)*(25*rows) := by
    apply eqs.trans
    apply le_trans _ ((Nat.mul_le_mul_left M mass).trans_eq (by ring))
    convert eqt using 1 <;> (try dsimp only [P]) <;> ring
  have small : 100^3*(224*2^1105*2*2)≤99^3*2^1180 := by decide
  rw [rising_split,st]; change D*(P*risingCount M r)≤_
  apply (Nat.mul_le_mul_left_iff (show 0<99^3*25*r^2*M by positivity)).mp
  calc
    _ = 99^3*25*r^2*M*(D*P*risingCount M r) := by ring
    _ ≤ _ := summed
    _ ≤ _ := by convert Nat.mul_le_mul_right (25*r^2*M*m*rows) small using 1 <;> ring

end Sweep
