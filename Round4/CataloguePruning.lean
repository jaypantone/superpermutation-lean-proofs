import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Round4.Catalogue
open Finset

/-- Draw a prescription in each cell, then erase the tail of every edge
whose two shapes were selected. Cross-cell independence is needed only
for an edge, even if many edges have a common endpoint. -/
theorem prune_catalogue {V Ω : Type*} [DecidableEq V] [DecidableEq Ω]
    (raw : Finset V) (draws : Finset Ω) (available : draws.Nonempty)
    (selected : V → Finset Ω) (out : V → Finset V) (r : Nat) (hr : 0 < r)
    (support : ∀ v ∈ raw, selected v ⊆ draws)
    (degree : ∀ v ∈ raw, (out v).card ≤ 12*r^2)
    (marginal : ∀ v ∈ raw, 72*r^2*(selected v).card = draws.card)
    (joint : ∀ v ∈ raw, ∀ u ∈ out v, (72*r^2)^2*((selected v) ∩ (selected u)).card ≤ draws.card) :
    ∃ catalogues : Ω → Finset V,
      (∀ w, catalogues w ⊆ raw ∧ (∀ v ∈ catalogues w, w ∈ selected v) ∧
        ∀ v ∈ catalogues w, ∀ u ∈ out v, u ∉ catalogues w) ∧
      raw.card * draws.card ≤ 87*r^2 * ∑ w ∈ draws, (catalogues w).card ∧
      ∃ w ∈ draws, raw.card ≤ 87*r^2*(catalogues w).card := by
  classical
  let lost (v : V) := (out v).biUnion fun u => selected v ∩ selected u
  let keep (v : V) := selected v \ lost v
  let cat (w : Ω) := raw.filter fun v => w ∈ keep v
  have sub (v : V) : lost v ⊆ selected v := by
    intro w hw
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hw
    exact (mem_inter.mp hu).1
  have survival (v : V) (hv : v ∈ raw) : draws.card ≤ 87*r^2*(keep v).card := by
    have bound : (72*r^2)^2*(lost v).card ≤ 12*r^2*draws.card := calc
      _ ≤ (72*r^2)^2 * ∑ u ∈ out v, (selected v ∩ selected u).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ u ∈ out v, (72*r^2)^2*(selected v ∩ selected u).card := mul_sum ..
      _ ≤ ∑ _u ∈ out v, draws.card := sum_le_sum (fun u hu => joint v hv u hu)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right draws.card (degree v hv)
    rw [← marginal v hv] at bound
    have debit : 6*(lost v).card ≤ (selected v).card := by
      apply Nat.le_of_mul_le_mul_left (c := 12*r^2*(72*r^2))
      · convert bound using 1 <;> ring
      · positivity
    have exactCount : (keep v).card + (lost v).card = (selected v).card := by
      dsimp only [keep]
      rw [card_sdiff_of_subset (sub v), Nat.sub_add_cancel (card_le_card (sub v))]
    have ratio : 72*(selected v).card ≤ 87*(keep v).card := by omega
    rw [← marginal v hv]
    calc
      _ = r^2 * (72*(selected v).card) := by ring
      _ ≤ r^2 * (87*(keep v).card) := Nat.mul_le_mul_left _ ratio
      _ = _ := by ring
  have incidence : (∑ w ∈ draws, (cat w).card) = ∑ v ∈ raw, (keep v).card := calc
    _ = ∑ w ∈ draws, ∑ v ∈ raw, (if w ∈ keep v then 1 else 0 : Nat) := by simp [cat]
    _ = ∑ v ∈ raw, ∑ w ∈ draws, (if w ∈ keep v then 1 else 0 : Nat) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [sum_boole]
      have hh : draws.filter (· ∈ keep v) = keep v := by
        ext w
        exact mem_filter.trans ⟨And.right, fun hw => ⟨support v hv (mem_sdiff.mp hw).1, hw⟩⟩
      rw [hh]; rfl
  have lower := sum_le_sum (s := raw) (fun v hv => survival v hv)
  rw [← mul_sum, ← incidence] at lower
  simp only [sum_const, smul_eq_mul] at lower
  refine ⟨cat, ?_, lower, ?_⟩
  · intro w
    refine ⟨filter_subset .., fun v hv => (mem_sdiff.mp (mem_filter.mp hv).2).1, ?_⟩
    intro v hv u edge hu
    obtain ⟨sv,safe⟩ := mem_sdiff.mp (mem_filter.mp hv).2
    exact safe (mem_biUnion.mpr ⟨u,edge,mem_inter.mpr ⟨sv,(mem_sdiff.mp (mem_filter.mp hu).2).1⟩⟩)
  · by_contra! hall
    have strict := sum_lt_sum_of_nonempty available hall
    rw [← mul_sum] at strict
    simp only [sum_const, smul_eq_mul] at strict
    exact (not_lt_of_ge lower) (by simpa only [Nat.mul_comm draws.card raw.card] using strict)

end Round4.Catalogue
