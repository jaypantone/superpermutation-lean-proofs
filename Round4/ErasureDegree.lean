import Round4.MarkedGaps

namespace Round4.Catalogue
open Finset

variable {nOrd M g : Nat} [NeZero M]

/-- With k=nOrd+1 positions, the empty boundary and the nonempty proper
prefixes of the speed-three and speed-one sweeps give exactly 2k−1 codes. -/
abbrev Prefix (nOrd : Nat) := Option (Bool × Fin nOrd)

/-- Zero-based time of a cell in the speed-three sweep. Here
`g=nOrd−i` is its zero-based time at speed one. -/
def thirdRank (nOrd g : ℕ) : ℕ :=
  g/3 + (if g%3=2 then 0 else if g%3=0 then nOrd/3 else 2*(nOrd/3)+1)

def Prefix.mask (p : Prefix nOrd) (i : Fin (nOrd+1)) : Bool :=
  match p with
  | none => false
  | some (false,t) => decide (thirdRank nOrd (nOrd-i.val) ≤ t.val)
  | some (true,t) => decide (nOrd ≤ i.val+t.val)

def phaseSum (δ : Fin (nOrd+1) → Bool) : ZMod M :=
  (∑ i, ((δ i).toNat : ZMod M)) - (nOrd+1 : ZMod M)*(δ 0).toNat

theorem completion_mean {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g) (δ)
    {S : Finset (ZMod M)} {x y : ZMod M} (hx : x ∉ S) (full : fullSites q δ y = insert x S) :
    x + (∑ z ∈ S, z) = (bias q:ZMod M) + phaseSum δ + (nOrd+1 : ZMod M)*y := by
  calc
    _ = ∑ z ∈ fullSites q δ y, z := by rw [full,sum_insert hx]
    _ = ∑ i, site q δ y i := sum_image (fun _ _ _ _ h => site_injective hq hg δ y h)
    _ = _ := by simp [site,phaseSum,sum_add_distrib,sum_sub_distrib]; ring

/-- With both marks translated to a common coordinate system, S is the
observed set of k−1 stationary sites and x is the unobserved site. -/
def Completes (q : Shape nOrd M) (δ : Fin (nOrd+1) → Bool) (S : Finset (ZMod M)) : Prop :=
  ∃ y x, x ∉ S ∧ fullSites q δ y = insert x S

noncomputable def completions (raw : Finset (Shape nOrd M)) (δ : Fin (nOrd+1) → Bool)
    (S : Finset (ZMod M)) : Finset (Shape nOrd M) := by
  classical
  exact raw.filter fun q => Completes q δ S

omit [NeZero M] in
private theorem mem_completions {raw : Finset (Shape nOrd M)} {q : Shape nOrd M} {δ S} :
    q ∈ completions raw δ S ↔ q ∈ raw ∧ Completes q δ S := by classical simp [completions]

/-- The source mark is the omitted site. Normalize its physical position
to zero and retain exactly the other sites. -/
def observation (q : Shape nOrd M) (p : Prefix nOrd) : Finset (ZMod M) :=
  (fullSites q p.mask 0).erase 0

noncomputable def markedNeighbours (raw : Finset (Shape nOrd M)) (q : Shape nOrd M) :
    Finset (Shape nOrd M) := (univ : Finset (Prefix nOrd × Prefix nOrd)).biUnion fun ph =>
      completions raw ph.2.mask (observation q ph.1)

omit [NeZero M] in
theorem mem_markedNeighbours {raw : Finset (Shape nOrd M)} {q v : Shape nOrd M} :
    v ∈ markedNeighbours raw q ↔ v ∈ raw ∧ ∃ p t : Prefix nOrd, Completes v t.mask (observation q p) := by
  classical
  simp only [markedNeighbours, mem_biUnion, mem_univ, true_and, mem_completions, Prod.exists]
  aesop

theorem degree_unit_of_padding (odd : Odd nOrd) (pad : Nat.ModEq ((nOrd+2)*nOrd) M (nOrd+2)) :
    IsUnit (nOrd : ZMod M) := by
  apply (ZMod.isUnit_iff_coprime ..).2
  have h := pad.of_dvd (dvd_mul_left nOrd (nOrd+2))
  change nOrd.gcd M = 1
  rw [Nat.gcd_comm, h.gcd_eq, Nat.add_comm nOrd 2, Nat.gcd_add_self_left]
  exact Nat.coprime_two_left.mpr odd

end Round4.Catalogue
