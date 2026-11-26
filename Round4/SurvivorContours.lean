import Round4.StageSurvival
import Round4.LiteralContour
import Round4.CrossBlockRows
import Round4.OffsetOccupancy

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair CoefficientTwoPrecision
open MacroCatalogue FiniteRoles SuperpermutationUpperBound
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ↪ K} {a : Line K}

noncomputable def sharedRole (A : Role (d+2) ≃ Fin (d+3)) (b : Neighbour x a) : Option Nat :=
  (A.symm (sharedIndex b)).map Fin.val

/-- A geometry counted by the survival average gives a common literal
program for every retained offset of this circle. Its actual prefix at a
flagged slot cannot hold the named control, including during parking. -/
theorem survivor_contours (embed : Point (d+3) K ↪ Nat) (q : Shape (d+1) M) (raw : RawGeometry r h q)
    (rk : d+3=r) (hr : 4096≤r) (div : 391∣r) (aligned : r∣M) (deep : 1000000000000*r^6≤M)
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
    ∃ cut : ZMod M, ∃ p : List Macro, batchCount p=M ∧ r∣normalCount p ∧ .parking true∉p ∧
      (∀ u, Realized controls old bg (fun c => embed (point x a c)) (FiniteRoles.execute (offsetWord (d+2) (391*u)) A)
        q ⟨cut.val,cut.val_lt⟩ p) ∧
      ∀ (u n : Nat) (hn : n<(FiniteProgram.word (d+2) p).length) (b : Neighbour x a) (j : Fin (d+2)),
        (cut+(n/(d+2):Nat),(sharedRole A b,j.rev.val))∈flags →
        FiniteRoles.execute ((FiniteProgram.word (d+2) p).take n)
          (FiniteRoles.execute (offsetWord (d+2) (391*u)) A) (some j.rev)≠sharedIndex b := by
  intro flags
  obtain ⟨_,budget,cover⟩ := surv
  have pow := Nat.pow_le_pow_right (by omega : 0<r) (by decide : 2≤6)
  have big : 100*r*(2*r+2)≤M := by nlinarith only [hr,pow,deep,Nat.mul_le_mul_right r hr]
  have space : 6500*r<M := by nlinarith only [hr,pow,deep,Nat.mul_le_mul_right r hr]
  have role (e) (mem : e∈flags) : PositiveParking.roleIndex e.2.1≤d+2 := by
    obtain ⟨b,j,c,eq,_⟩ := (mem_stationaryFlags ..).mp mem
    rw [show e.2.1=sharedRole A b from congrArg Prod.fst eq]; unfold sharedRole
    cases A.symm (sharedIndex b) <;> simp [PositiveParking.roleIndex] <;> omega
  have k : d+2+1=r := rk
  obtain ⟨cut,p,hb,hn,order,_,avoid,instances⟩ := literal_repair (H := 391) (by omega : 4≤d+2)
    (k ▸ div) (k ▸ aligned) (by omega) (by rw [k]; exact big) flags (by rw [k]; exact budget)
    role (repair_palette flags hr space cover) controls old nonempty nodup satellite bg (fun c => embed (point x a c))
    bg.injective (embed.injective.comp (point x a).injective) apart support active projection
    q raw.sorted (raw_robust raw) raw.coding.gaps.anchor
  refine ⟨cut,p,hb,k ▸ hn,order,fun u => instances _,?_⟩
  intro u n hn' b j he
  exact occupied_excluded (by omega : 0<d+2) hb flags avoid A u n hn' (sharedIndex b) j he

end Round4.AffineBlocks

