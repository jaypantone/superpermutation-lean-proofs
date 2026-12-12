import Round4.StageSurvival
import Round4.LiteralContour
import Round4.CrossBlockRows
import Arrow.Shared

variable [Wave.Plan]

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open MacroCatalogue FiniteRoles SuperpermutationUpperBound
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K} {a : Line K}

theorem survivor_contours (embed : Point (d+3) K ↪ Nat) (q : Shape (d+1) M) (raw : RawGeometry r h q)
    (rk : d+3=r) (hr : Wave.floor≤r) (aligned : r∣M) (deep : 2^120*r^3≤M) (hk : Arrow.Sized (d+2))
    (w : Guards x a ↪ Sites M) (cat : Neighbour x a → Finset (Shape (d+1) M))
    (A : Role (d+2) ≃ Fin (d+3))
    (surv : Survives embed q r h (sharedRole A) (fun j => j.rev.val) w cat)
    (controls old : List Nat) (nonempty : 0<old.length) (nodup : (controls++old).Nodup)
    (satellite : 9∉controls++old) (bg : Fin M ↪ Nat)
    (apart : ∀ c i, embed (point x a c)≠bg i)
    (support : ∀ z, z∈controls++old ↔ (∃ i, bg i=z) ∨ ∃ c, embed (point x a c)=z)
    (active : ∀ c, embed (point x a c)∈controls)
    (projection : CyclicEq old (((List.finRange M).map bg).filter (fun z => decide (z∉controls)))) :
    let flags := stationaryFlags embed q r h (sharedRole A) (fun j => j.rev.val) w cat
    ∃ a₀ : Arrow.Pace (d+3) M, ∃ P : ℕ → Arrow.Clock (d+3) M, ∀ u, let p := P u
      Arrow.Follows a₀ u p ∧
      (Realized controls old bg (fun c => embed (point x a c)) (Arrow.state A (p.phase 0)) q 0 hk p) ∧
      ∀ (n : Nat) (hn : n<(p.word hk).length) (b : Neighbour x a) (j : Fin (d+2)),
        (((n/(d+2):Nat):ZMod M),(sharedRole A b,j.rev.val))∈flags →
        Arrow.running hk p n A (some j.rev)≠sharedIndex b := by
  intro flags
  obtain ⟨_,test⟩ := surv
  have power := Nat.pow_le_pow_right (by omega : 0<r) (show 1≤3 by decide)
  rw [pow_one] at power
  obtain ⟨a₀,P,ok⟩ := Arrow.family test hr deep aligned
  subst r
  refine ⟨a₀,P,fun u => ⟨(ok u).1,?_,?_⟩⟩
  · exact literal hk (by omega) controls old nonempty nodup satellite bg (fun c => embed (point x a c))
      bg.injective (embed.injective.comp (point x a).injective) apart support active projection
      q raw.sorted (raw_robust raw) raw.coding.gaps.anchor A a₀ (P u) u (ok u).1
  · intro n hn b j flag
    exact Arrow.guarded hk (P u) _ (ok u).2 A n hn (sharedIndex b) j.rev flag

end Round4.AffineBlocks
