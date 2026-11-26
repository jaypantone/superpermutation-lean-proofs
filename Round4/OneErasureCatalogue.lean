import Round4.ShapeCatalogues
import Round4.DiagonalMatching
import Round4.ResidueRigidity
import Mathlib.NumberTheory.Bertrand

namespace Round4.Catalogue
open Finset
variable {M nOrd p g L : Nat} [NeZero M]

private theorem mod_equal {n x y : Nat} [NeZero n] (h : Fin.ofNat n x = Fin.ofNat n y) :
    (x : ZMod n) = y := (ZMod.natCast_eq_natCast_iff' ..).mpr (congrArg Fin.val h)

/-- The two terminal residues and the two prime moments in the published
prescription already distinguish every pair of conflicting shapes in a cell. -/
theorem within_cell_unique [Fact p.Prime] {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (hg : 0 < g) (hL : 0 < L) (hd : 2 ≤ nOrd) (hp : nOrd+1 < p)
    (size : (nOrd+1)*L < M) (room : 2*L+4 ≤ M)
    (same : cell L q = cell L v) (sep : Separated L q) (conf : PositionalConflict q v)
    (check : (prescription (p := p) (by omega) v).2 = (prescription (p := p) (by omega) q).2) :
    q = v := by
  have res {i : Fin (nOrd+1)} (e : Fin.ofNat 3 (v i).val = Fin.ofNat 3 (q i).val) :
      (3 : ℤ) ∣ displacement q v i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simp [displacement,mod_equal e]
  have moment (f : Fin (nOrd+1) → Nat)
      (e : Fin.ofNat p (∑ i, f i*(v i).val) = Fin.ofNat p (∑ i, f i*(q i).val)) :
      (∑ i, (f i : ZMod p)*(displacement q v i : ZMod p)) = 0 := by
    have h := mod_equal e
    simp only [Nat.cast_sum,Nat.cast_mul] at h
    simp only [displacement,Int.cast_sub,Int.cast_natCast,mul_sub,sum_sub_distrib,h,sub_self]
  have m1 := moment (fun i => i.val) (congrArg (fun t => t.2.2.1) check)
  have m2 := moment (fun i => i.val^2) (congrArg (fun t => t.2.2.2) check)
  simp only [Nat.cast_pow] at m2
  obtain ⟨zero,miss,p1,p2,c,form⟩ := diagonal_form hq hv hg hL hd size room same sep conf
  have vanish := residue_rigidity hd hp (displacement q v)
    (by simp [displacement,hq.anchor,hv.anchor]) zero
    (res (i := ⟨nOrd,by omega⟩) (congrArg (fun t => t.2.1) check))
    (res (i := ⟨nOrd-1,by omega⟩) (congrArg Prod.fst check))
    m1 m2 miss p1 p2 c form
  funext i
  apply Fin.ext
  have h := vanish i; unfold displacement at h; omega

/-- Only the following parts of the raw shape conditions in section 1
enter the coding proof. Further population tests can restrict raw freely. -/
structure CodingShape (g L : Nat) (q : Shape nOrd M) : Prop where
  gaps : GapShape g q
  bins : Binned L q
  clean : ¬Exceptional (g+1) q
  differences : Separated L q

/-- The actual bare shapes have disjoint one-erasure positional envelopes
in every catalogue. Cardinalities refer to one common draw, also used for
the marginal and the expectation. -/
theorem one_erasure_catalogue (raw : Finset (Shape nOrd M)) (valid : ∀ q ∈ raw, CodingShape g L q)
    (hd : 2 ≤ nOrd) (hg : 0 < g) (hL : 0 < L) (size : (nOrd+1)*L < M)
    (room : 2*L+4 ≤ M) (odd : Odd nOrd) (pad : Nat.ModEq ((nOrd+2)*nOrd) M (nOrd+2)) :
    let Ω := (Fin (nOrd+1) → Fin M) → Fin (72*(nOrd+2)^2)
    ∃ cats : Ω → Finset (Shape nOrd M),
      (∀ w, cats w ⊆ raw) ∧
      (∀ w, ∀ q ∈ cats w, ∀ v ∈ cats w, PositionalConflict q v → q=v) ∧
      (∀ q, 72*(nOrd+2)^2 * (univ.filter (fun w => q ∈ cats w)).card ≤ Fintype.card Ω) ∧
      raw.card * Fintype.card Ω ≤ 87*(nOrd+2)^2 * ∑ w, (cats w).card := by
  obtain ⟨p,prime,lower,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (nOrd+2) (by omega)
  have : Fact p.Prime := ⟨prime⟩
  have hp : p < 2*(nOrd+2) := by
    by_contra! big
    have eq : p=2*(nOrd+2) := by omega
    have div : 2 ∣ p := ⟨nOrd+2,eq⟩
    have := (Nat.dvd_prime prime).mp div
    omega
  obtain ⟨cats,subset,checks,cellEq,marginal,avg⟩ := draw_shape_catalogues raw (by omega) hp
    (fun q hq => (valid q hq).gaps) (fun q hq => (valid q hq).bins)
    (fun q hq => (valid q hq).clean) hg hL odd pad
  refine ⟨cats,subset,?_,marginal,avg⟩
  intro w q hq v hv conf
  have qg := valid q (subset w hq)
  have vg := valid v (subset w hv)
  have same := cellEq w q hq v hv conf
  exact within_cell_unique qg.gaps vg.gaps hg hL hd (by omega : nOrd+1 < p) size room same
    qg.differences conf (congrArg Prod.snd (checks w q hq v hv same).symm)

end Round4.Catalogue
