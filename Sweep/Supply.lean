import Sweep.Dimensions
import Crest.Prune

variable [Wave.Plan]

/-! The same raw family counted by Pantone admits a denser distribution.
The one-point marginal grows proportionately. -/
namespace Sweep
open Round4.Catalogue Finset Real
attribute [local instance 10] Classical.propDecidable

private theorem physical_at {n M g L b d H R : ℕ} [NeZero M] [NeZero R] (eq : n+2=R) (trip : n=3*(n/3)) (big : 4≤n/3) (raw : Finset (Shape n M)) (valid : ∀ q ∈ raw, CodingShape g L q)
    (hd : 2 ≤ n) (hg : 0 < g) (hL : 0 < L) (size : (n+1)*L+n < M)
    (room : 16*n < M) (space : 2*L+4 ≤ M)
    (hb : 0<b) (hk : n+1 < b^d) (enough : colors n g M b d ≤ H) :
    let Ω := Ticket M H × ZMod R
    ∃ cats : Ω → Finset (Shape n M),
      (∀ w, cats w ⊆ raw) ∧
      (∀ w, ∀ q ∈ cats w, Radius.tint R q = w.2) ∧
      (∀ w, ∀ q ∈ cats w, ∀ v ∈ cats w, q ≠ v → ∀ dir dir' l l' a b,
        ((sweepSites q dir l a) ∩ (sweepSites v dir' l' b)).card < n) ∧
      raw.card*Fintype.card Ω = (16*H*R)*∑ w, (cats w).card := by
  subst R
  exact physical trip big raw valid hd hg hL size room space hb hk enough

theorem dense_catalogue (r M : Nat) [NeZero M] [NeZero r] (hr : 4096 ≤ r) (res : r%3=2) (short : M≤r^4) (stage : 2^120*r^2*radial r ≤ M)
    (b : ℕ) (big : 4096≤b) (lo : r≤b^Wave.dims) (hi : Suitable b r)
    (odd : Odd r) (pad : Nat.ModEq (r*(r-2)) M r) :
    let d := r-3
    let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
    let Ω := Ticket M (draws r (b^Wave.save)) × ZMod r
    ∃ (raw : Finset (Shape (d+1) M)) (cats : Ω → Finset (Shape (d+1) M)),
      (∀ q ∈ raw, (RawGeometry r h q ∧ BalancedShape r q) ∧ Crest.Good r q) ∧
      M^d ≤ 224*(d+1).factorial*raw.card ∧
      (∀ u, cats u ⊆ raw) ∧
      (∀ u, ∀ q ∈ cats u, ∀ v ∈ cats u, q≠v → ∀ dir dir' n n' a b,
        ((sweepSites q dir n a) ∩ (sweepSites v dir' n' b)).card < d+1) ∧
      (∀ u, ∀ q ∈ cats u, Radius.tint r q = u.2) ∧
      b^Wave.save * raw.card * Fintype.card Ω ≤ 2^1104*r^3 * ∑ u, (cats u).card := by
  classical
  let d := r-3
  let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
  let J := M-h
  let L := 1000000*r
  have rp : 0<r := by omega
  have dr : d+3=r := by dsimp [d]; omega
  have eqr : d+1+2=r := by omega
  have sub : d+1=r-2 := by omega
  have depth := radial_stage _ _ stage
  have powers (a : Nat) (ha : a≤3) : r^a ≤ r^3 := Nat.pow_le_pow_right rp ha
  have sq := powers 2 (by decide); have cube := powers 3 (by decide)
  have one := powers 1 (by decide); rw [pow_one] at one
  have scale : SampleScale r M d h J := sample_scale r M hr (by omega)
  obtain ⟨base,basevalid,large⟩ := section_one_catalogue r M hr stage odd pad
  have odd' : Odd (d+1) := by obtain ⟨k,hk⟩ := odd; exact ⟨k-1,by omega⟩
  have pad' : Nat.ModEq ((d+1+2)*(d+1)) M (d+1+2) := by rw [eqr,sub]; exact pad
  have unit := degree_unit_of_padding (M := M) odd' pad'
  let raw := base.filter (Crest.Good r)
  have small := Crest.prune hr dr short depth unit base
    (fun q z => ⟨(basevalid q z).1.sorted,(basevalid q z).1.coding.gaps.anchor⟩) large
  have valid (q) (hq : q ∈ raw) : (RawGeometry r h q ∧ BalancedShape r q) ∧ Crest.Good r q :=
    ⟨basevalid q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have hlt : 0<h-1 := by have := sample_height_large scale; omega
  have long : (d+1+1)*L+(d+1) < M := by
    have p : (d+1+1)*L ≤ r*L := Nat.mul_le_mul_right _ (by omega)
    have eq : r*L=1000000*r^2 := by dsimp [L]; ring
    omega
  have room : 2*L+4 ≤ M := by dsimp [L]; omega
  have bound : colors (d+1) (h-1) M b Wave.dims ≤ draws r (b^Wave.save) := by
    rw [sub]
    exact full_palette hr depth big lo hi (Nat.sub_le ..)
  have families := physical_at (L:=L) eqr (by omega) (by omega) raw
    (fun q hq => (valid q hq).1.1.coding) (by omega) hlt (by dsimp [L]; positivity)
    long (by omega) room (by omega) (by omega) bound
  obtain ⟨cats,subset,mono,compat,avg⟩ := families
  obtain ⟨ap,ar,_⟩ := gain_bounds big lo hi
  obtain ⟨_,ub⟩ := draws_bounds hr ap ar
  refine ⟨raw,cats,valid,small,subset,compat,mono,?_⟩
  rw [Nat.mul_assoc,avg,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  convert Nat.mul_le_mul_right r ub using 1 <;> ring
end Sweep
