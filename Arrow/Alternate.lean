import Round4.ExceptionalErasure

/-! Uniform oscillation of either order. Every stride of three meets a suffix.
Translating by three reverses the sign and leaves just two end terms per lane. -/
namespace Arrow
open Finset Round4.Catalogue
variable {n : ℕ}

private theorem slide (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range n, f (i+3)) = (∑ i ∈ range n, f i) +
      (∑ i ∈ range 3, f (i+n)) - (∑ i ∈ range 3, f i) := by
  have h := sum_range_add f 3 n
  rw [Nat.add_comm 3 n,sum_range_add f n 3] at h
  simp only [add_comm 3,add_comm n] at h
  linarith

private theorem triangle (f : ℕ → ℤ) (m : ℕ) :
    |∑ i ∈ range m, (-1:ℤ)^i*f i| ≤ ∑ i ∈ range m, |f i| := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  apply sum_congr rfl; intro i _
  rw [abs_mul,abs_pow]; simp

theorem by_three (f : ℕ → ℤ) (lo : ℤ) (bounds : ∀ i,lo≤f i ∧ f i≤lo+1)
    (unit : ∀ i,|f i| ≤ 1) (mono : ∀ i,f i≤f (i+3)) (n : ℕ) :
    |∑ i ∈ range n, (-1:ℤ)^i*f i| ≤ 4 := by
  let g := fun i : ℕ => (-1:ℤ)^i*f i
  let s := ∑ i ∈ range n, g i
  let t := ∑ i ∈ range n, g (i+3)
  have cap (a : ℕ) : |∑ i ∈ range 3, g (i+a)| ≤ 3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range 3, (1:ℤ) := by
        apply sum_le_sum; intro i _
        dsimp [g]; rw [abs_mul,abs_pow]; simpa using unit (i+a)
      _ = 3 := by simp
  have gap : |t-s| ≤ 6 := by
    have z := slide g n
    have z0 := cap 0
    simp only [add_zero] at z0
    change t = s + _ - _ at z
    have zz := cap n
    rw [abs_le] at z0 zz ⊢
    omega
  let diff := fun i => f (i+3) - f i
  have up : (∑ i ∈ range n, |diff i|) ≤ 3 := by
    have walk := slide f n
    have lim : (∑ i ∈ range 3, f (i+n)) - ∑ i ∈ range 3, f i ≤ 3 := by
      rw [←sum_sub_distrib]
      refine (sum_le_sum (fun i _ => show f (i+n) - f i ≤ 1 from by
        have := bounds (i+n); have := bounds i; omega)).trans ?_
      simp
    have z : ∀ i, |diff i| = f (i+3)-f i := fun i => abs_of_nonneg (sub_nonneg.mpr (mono i))
    simp_rw [z]; rw [sum_sub_distrib]; omega
  have eq : (∑ i ∈ range n, (-1:ℤ)^i*diff i) = -(s+t) := by
    dsimp only [s,t]
    rw [←sum_add_distrib,←sum_neg_distrib]
    apply sum_congr rfl; intro i _
    dsimp [diff,g]; rw [pow_add]; ring
  have e := (triangle diff n).trans up
  rw [eq] at e
  change |s|≤4
  rw [abs_le] at e gap ⊢
  omega

def widened (p : Prefix n) (i : ℕ) : ℤ :=
  if hi : i<n+1 then (p.mask ⟨i,hi⟩).toNat else 1

theorem step_three (p : Prefix n) (i : ℕ) : widened p i ≤ widened p (i+3) := by
  have le (j) : widened p j ≤ 1 := by
    unfold widened; split
    · cases p.mask _ <;> decide
    · exact le_rfl
  by_cases small : i+3<n+1
  · have rem : (n-i)%3=(n-(i+3))%3 := by omega
    have r : thirdRank n (n-(i+3)) ≤ thirdRank n (n-i) := by
      unfold thirdRank; rw [rem]; omega
    have ok {a b : Prop} [Decidable a] [Decidable b] (ab : a → b) :
        (decide a).toNat ≤ (decide b).toNat := by
      by_cases hh : a
      · simp [hh, ab hh]
      · simp [hh]
    rcases p with _|⟨_|_,w⟩ <;> simp [widened,small,show i<n+1 by omega,Prefix.mask] <;>
      apply ok <;> omega
  · rw [show widened p (i+3)=1 by simp [widened,small]]
    exact le _

theorem mask_bound (p : Prefix n) :
    |∑ i : Fin (n+1), (-1:ℤ)^i.val*bitShift p.mask i| ≤ 4 := by
  let z : ℤ := (p.mask 0).toNat
  let f := fun i => widened p i - z
  have b : 0≤z ∧ z≤1 := by dsimp [z]; cases p.mask 0 <;> decide
  have lim (i) : 0 ≤ widened p i ∧ widened p i ≤ 1 := by
    unfold widened; split
    · cases p.mask _ <;> decide
    · decide
  have h := by_three f (-z)
    (fun i => by have := lim i; dsimp [f]; omega)
    (fun i => by have := lim i; dsimp [f]; rw [abs_le]; omega)
    (fun i => by have := step_three p i; dsimp [f]; omega) (n+1)
  rw [←Fin.sum_univ_eq_sum_range] at h
  simpa only [f,z,widened,dif_pos (Fin.isLt _),Fin.eta,bitShift] using h

end Arrow
