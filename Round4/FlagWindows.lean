import Round4.FlagWitness

namespace Round4.AffineBlocks.FlagWitness
open Finset Round4.Catalogue Round4.RendererRanks Round4.GuardPatterns Round4.GuardSampling Round4.PeriodicRepair
variable {K α : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α]
variable {M m d r h T : Nat} [NeZero M]
variable {x : Fin (d+3) ↪ K} {a : Line K} {b : Neighbour x a} {embed : Point (d+3) K ↪ α}
variable {q : Shape (d+1) M} {w : Guards x a ↪ Sites M} {cat : Finset (Shape (d+1) M)}
variable {t t' : ZMod M} {j j' : Fin (d+2)} {c : Choice (Fin (d+2))}

theorem window_room (hr : 4096≤r) : 2*((6500*r:Nat)+1:ℤ)≤6*((1000000*r^2:Nat):ℤ)+20 := by
  have high := Nat.mul_le_mul_right r hr; rw [sq]; push_cast; exact_mod_cast (show 2*(6500*r+1)≤6*(1000000*(r*r))+20 by omega)

theorem same_window (H : FlagWitness b embed q r h w cat t j c) (G : FlagWitness b embed q r h w cat t' j' c)
    (hr : 4096≤r) (rk : d+3=r) (stage : 1000000000000*r^6≤M) (start : ZMod M)
    (left : (t-start).val≤6500*r) (right : (t'-start).val≤6500*r) :
    j=j' ∧ (t-start).val≤(t'-start).val+32*r := by
  let T := 6500*r
  let Δ : ℤ := ((t-start).val:ℤ)-(t'-start).val
  let a := timeCoeff (d+2) c
  have scalar : a=1 ∨ a=1-((d+2:Nat):ℤ) := by dsimp [a,timeCoeff]; split_ifs <;> simp
  have weight : a.natAbs≤r := by rcases scalar with e|e <;> rw [e] <;> omega
  have span : |Δ|≤(T:ℤ) := by dsimp [Δ,T]; rw [abs_le]; omega
  have time : t-t'=(Δ:ZMod M) := by dsimp [Δ]; push_cast; simp only [ZMod.natCast_zmod_val]; abel
  have raw : RawGeometry r h q := H.shape ▸ H.rawF
  have same := single_slot raw j j' a scalar (by exact_mod_cast weight) t t' _ Δ time span (H.coarse hr rk) (G.coarse hr rk)
    (by exact_mod_cast (window_scales hr).2.1)
  subst j'
  have room := window_room hr
  have native1 := H.native t' Δ (by rw [← time]; abel) span room
  have native2 := G.native t' 0 (by simp) (T := T) (by simp) room
  simp only [Int.cast_zero,mul_zero,add_zero] at native2
  have size : 2*((r*T:Nat):ℤ)+2*(nativeRadius d a:ℤ)<M := by
    have pow := Nat.pow_le_pow_right (by omega : 0<r) (by decide : 2≤6)
    have bound := Nat.mul_le_mul weight (show d+5≤r+2 by omega)
    have high := Nat.mul_le_mul_right r hr
    dsimp [nativeRadius,T]; exact_mod_cast (show 2*(r*(6500*r))+2*(9*(d+2)+a.natAbs*(d+5))<M by
      rw [sq] at pow; nlinarith only [pow,stage,bound,high,rk,hr])
  have nz : a≠0 := by rcases scalar with e|e <;> omega
  have mul : |a*Δ|≤2*((r*T:Nat):ℤ) := by
    have wa : |a|≤(r:ℤ) := by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr weight)
    rw [abs_mul]; push_cast
    exact (mul_le_mul wa span (abs_nonneg Δ) (by positivity : 0≤(r:ℤ))).trans (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity))
  have close := hull_diameter d r M (r*T) a Δ _ rk nz mul size native2 native1
  exact ⟨rfl,by dsimp [Δ] at close; rw [abs_le] at close; omega⟩

end Round4.AffineBlocks.FlagWitness

