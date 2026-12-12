import Arrow.Sequence
import Round4.PhysicalDecoding
import Quantitative.CanonicalRowState

namespace Arrow
open CoefficientTwoPrecision BatchPrefixes FiniteRoles
open Round4.RendererRanks Round4.Catalogue Round4.PeriodicRepair PositiveParking
variable {M k d : ℕ} {C : Type}

theorem sweep (hk : Sized (d+2)) (p : Clock (d+2+1) M) (n : ℕ)
    (hn : n<(p.word hk).length) :
    SweepMask (fun i => prefixPhases (p.batches hk) n i.rev) := by
  let a := n%(d+2)
  have lt : a<d+2 := Nat.mod_lt _ (by omega)
  let b := p.slow (n/(d+2))
  have ph (i : Fin (d+2)) : prefixPhases (p.batches hk) n i.rev=decide (visit (d+2) b i.rev.val < a) :=
    p.mask hk n hn i.rev
  by_cases zero : a=0
  · exact ⟨none,fun i => by simp only [bitShift,ph,zero,Prefix.mask]; simp⟩
  let last : Fin (d+1) := ⟨a-1,by omega⟩
  refine ⟨some (b,last),?_⟩
  have one (i : Fin (d+2)) : prefixPhases (p.batches hk) n i.rev=Prefix.mask (some (b,last)) i := by
    rw [ph]
    cases b <;> simp only [Prefix.mask,visit,Fin.val_rev,Bool.false_eq_true,ite_false,ite_true,last,show d+2-(i.val+1)=d+1-i.val by omega,show d+2-1=d+1 by omega] <;>
      apply decide_eq_decide.mpr <;> omega
  intro i; simp only [bitShift,one]

theorem guarded (hk : Sized k) (p : Clock (k+1) M) (flags : Finset (ZMod M × Flag))
    (safe : Avoids flags p) (A : Role k ≃ C) (n : ℕ) (hn : n<(p.word hk).length) (v : C) (i : Fin k)
    (mem : (((n/k:ℕ):ZMod M),((A.symm v).map Fin.val,i.val))∈flags) :
    FiniteRoles.execute ((p.word hk).take n) (state A (p.phase 0)) (some i)≠v := by
  intro eq
  have height := p.position hk A n hn i
  dsimp only at height
  rw [eq,coord_some] at height
  have time := BatchTime.batch_time_lt (by have := hk.big; omega) _ (p.orders hk) (p.length_batches hk) n hn
  refine safe _ time _ mem (p.phase (n/k+(prefixPhases (p.batches hk) n i).toNat)) ?_ ?_
  · cases prefixPhases (p.batches hk) n i <;> simp
  · rw [pos,coord_nat] at height; exact height.symm

end Arrow
