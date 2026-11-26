import Round4.ContourRows
import Quantitative.CountingRatios

namespace Round4.PeriodicRepair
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
theorem inventory_density (hr : 4096≤r) (size : d+3=r) (st : m+G=M)
    (deep : 1000*r^2≤M) (overhead : 99*M≤100*m)
    (stock : D^2*risingCount m G*(r-1)*M^d≤(7*87*2*782)*r^2*N)
    (floor : N*(25*(r-2)-1)*M^2≤25*rows) :
    D^2*risingCount m (G+r)≤2^20*m*rows := by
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
  have factors := Nat.mul_le_mul (Nat.mul_le_mul prod overhead) (Nat.mul_le_mul roles (le_refl (D^2*P)))
  have power : M^r=M^d*M^2*M := by rw [← size,pow_add]; ring
  rw [power] at factors
  have supply := Nat.mul_le_mul_right ((100^3)*m*(25*(r-2)-1)*M^2) stock
  have mass := Nat.mul_le_mul_left (100^3*m*((7*87*2*782)*r^2)) floor
  have eqs : 99^3*25*r^2*M*(D^2*P*risingCount M r)≤100^3*M*m*(25*(r-2)-1)*M^2*(D^2*P*(r-1)*M^d) := by
    convert factors using 1 <;> ring
  have eqt := Nat.mul_le_mul_left M supply
  have summed : 99^3*25*r^2*M*(D^2*P*risingCount M r)≤100^3*M*m*((7*87*2*782)*r^2)*(25*rows) := by
    apply eqs.trans
    apply le_trans _ ((Nat.mul_le_mul_left M mass).trans_eq (by ring))
    convert eqt using 1 <;> (try dsimp only [P]) <;> ring
  have small : 100^3*(7*87*2*782)≤99^3*2^20 := by decide
  rw [rising_split,st]; change D^2*(P*risingCount M r)≤_
  apply (Nat.mul_le_mul_left_iff (show 0<99^3*25*r^2*M by positivity)).mp
  calc
    _ = 99^3*25*r^2*M*(D^2*P*risingCount M r) := by ring
    _ ≤ _ := summed
    _ ≤ _ := by convert Nat.mul_le_mul_right (25*r^2*M*m*rows) small using 1 <;> ring

/-- Equations (8)'s price and safe-circle estimates follow directly
from the same contour count, including all advanced ports. -/
theorem inventory_price (hr : 4096≤r) (mM : m≤M) (deep : 1000*r^2≤m)
    (floor : N*(25*(r-2)-1)*M^2≤25*rows)
    (total : charge=2*(r-1)*M*N) (ports : circles≤2*(r-1)^2*N) :
    (m:ℚ)*(charge+circles:Nat)≤(2+2.1/(r:ℚ))*rows ∧ m*circles≤r*charge := by
  have rp : 0<(r:ℚ) := by exact_mod_cast (show 0<r by omega)
  have a : ((r-1:Nat):ℚ)=r-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have b : ((25*(r-2)-1:Nat):ℚ)=25*((r:ℚ)-2)-1 := by push_cast [Nat.cast_sub (show 1≤25*(r-2) by omega),Nat.cast_sub (show 2≤r by omega)]; ring
  have scale : (1000:ℚ)*r^2≤M := by exact_mod_cast deep.trans mM
  have pos : 0≤(r:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤r by omega))
  constructor
  · rw [total]; push_cast
    have c : (circles:ℚ)≤2*((r:ℚ)-1)^2*N := by rw [← a]; exact_mod_cast ports
    have f := (Nat.cast_le (α := ℚ)).mpr floor; push_cast at f; rw [b] at f
    have hr' : (4096:ℚ)≤r := by exact_mod_cast hr
    have coeff : 25*(r:ℚ)*(2*(r-1)*M+2*(r-1)^2)≤(2*r+2.1)*(25*(r-2)-1)*M := by
      have pay := mul_le_mul (show 0.25*(r:ℚ)≤0.5*r-107.1 by linarith) scale
        (show 0≤1000*(r:ℚ)^2 by positivity) (by linarith)
      have sq : ((r:ℚ)-1)^2≤(r:ℚ)^2 := by nlinarith
      nlinarith only [pay,mul_le_mul_of_nonneg_left sq rp.le,show 0≤(r:ℚ)^3 by positivity]
    rw [a]; apply (mul_le_mul_iff_right₀ rp).mp
    have m' : (m:ℚ)≤M := by exact_mod_cast mM
    have cost := mul_le_mul m' (add_le_add_right c (2*((r:ℚ)-1)*M*N)) (by positivity) (by positivity)
    have all := mul_le_mul_of_nonneg_right coeff (show 0≤(M:ℚ)*N by positivity)
    have target := mul_le_mul_of_nonneg_left f (show (0:ℚ)≤2*r+2.1 by positivity)
    field_simp [rp.ne'] <;> nlinarith only [all,target,mul_le_mul_of_nonneg_left cost rp.le]
  · rw [total]; apply (Nat.mul_le_mul_left m ports).trans
    calc
      _ = 2*(r-1)*N*((r-1)*m) := by ring
      _ ≤ 2*(r-1)*N*(r*M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le ..) mM)
      _ = _ := by ring

end Round4.PeriodicRepair

