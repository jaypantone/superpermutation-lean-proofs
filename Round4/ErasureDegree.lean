import Round4.MarkedGaps

namespace Round4.Catalogue
open Finset

variable {nOrd M g : Nat} [NeZero M]

/-- With k=nOrd+1 positions, the empty boundary and the nonempty proper
prefixes of the ascending and descending sweeps give exactly 2k−1 codes. -/
abbrev Prefix (nOrd : Nat) := Option (Bool × Fin nOrd)

def Prefix.mask (p : Prefix nOrd) (i : Fin (nOrd+1)) : Bool :=
  match p with
  | none => false
  | some (false,t) => decide (i.val ≤ t.val)
  | some (true,t) => decide (nOrd ≤ i.val+t.val)

def phaseSum (δ : Fin (nOrd+1) → Bool) : ZMod M :=
  (∑ i, ((δ i).toNat : ZMod M)) - (nOrd+1 : ZMod M)*(δ 0).toNat

theorem completion_mean {q : Shape nOrd M} (hq : GapShape g q) (hg : 0 < g) (δ)
    {S : Finset (ZMod M)} {x y : ZMod M} (hx : x ∉ S) (full : fullSites q δ y = insert x S) :
    x + (∑ z ∈ S, z) = phaseSum δ + (nOrd+1 : ZMod M)*y := by
  calc
    _ = ∑ z ∈ fullSites q δ y, z := by rw [full,sum_insert hx]
    _ = ∑ i, site q δ y i := sum_image (fun _ _ _ _ h => site_injective hq hg δ y h)
    _ = _ := by simp [site,phaseSum,sum_add_distrib,sum_sub_distrib,hq.zeroSum]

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

theorem three_completions (raw : Finset (Shape nOrd M)) (geom : ∀ q ∈ raw, GapShape g q)
    (hg : 0 < g) (unit : IsUnit (nOrd : ZMod M)) (δ : Fin (nOrd+1) → Bool) (S : Finset (ZMod M)) :
    (completions raw δ S).card ≤ 3 := by
  classical
  let T := completions raw δ S
  by_cases hn : T.Nonempty
  · have data (q : T) := (mem_completions.mp q.property).2
    choose y x fresh full using data
    have shape (q : T) := geom q (mem_completions.mp q.property).1
    have mean (q : T) := completion_mean (shape q) hg δ (fresh q) (full q)
    have marked (q : T) : y q ∈ insert (x q) S := by
      have hm : site q.val δ (y q) 0 ∈ fullSites q.val δ (y q) := mem_image.mpr ⟨0,mem_univ _,rfl⟩
      rwa [site_mark (shape q),full q] at hm
    let code (q : T) : Option (markCandidates g S) :=
      if h : y q ∈ S then some ⟨y q,anchor_candidate (shape q) hg δ (y q) S h
        (by rw [full q]; exact subset_insert ..)⟩ else none
    have inj : Function.Injective code := by
      intro q v same
      have eqmark : y q = y v := by
        by_cases hq : y q ∈ S <;> by_cases hv : y v ∈ S
        · have h := Option.some.inj (by simpa only [code,dite_eq_left hq,dite_eq_left hv] using same)
          exact congrArg Subtype.val h
        · simp [code,hq,hv] at same
        · simp [code,hq,hv] at same
        · have ex := (mem_insert.mp (marked q)).resolve_right hq
          have ev := (mem_insert.mp (marked v)).resolve_right hv
          have eq : (nOrd:ZMod M)*y q = nOrd*y v := by
            have m := mean q; have n := mean v
            rw [← ex] at m; rw [← ev] at n
            linear_combination n - m
          exact unit.mul_right_inj.mp eq
      have ex : x q = x v := by
        have m := mean q; rw [eqmark] at m
        exact add_right_cancel (m.trans (mean v).symm)
      apply Subtype.ext
      apply shape_determined (shape q) (shape v) hg δ (y v)
      calc
        _ = fullSites q.val δ (y q) := by rw [eqmark]
        _ = insert (x q) S := full q
        _ = insert (x v) S := by rw [ex]
        _ = _ := (full v).symm
    obtain ⟨q,hq⟩ := hn
    let t : T := ⟨q,hq⟩
    have cap := at_most_two_marks (shape t) hg δ (y t) (x t) S (full t)
    have hc := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_coe,Fintype.card_option] at hc
    change T.card ≤ 3; omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    change T.card ≤ 3; simp [he]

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

theorem marked_degree (raw : Finset (Shape nOrd M)) (geom : ∀ q ∈ raw, GapShape g q)
    (hg : 0 < g) (unit : IsUnit (nOrd : ZMod M)) (q : Shape nOrd M) :
    (markedNeighbours raw q).card ≤ 3*(2*nOrd+1)^2 ∧ 3*(2*nOrd+1)^2 < 12*(nOrd+2)^2 := by
  constructor
  · have h := card_biUnion_le_card_mul (univ : Finset (Prefix nOrd × Prefix nOrd))
        (fun ph => completions raw ph.2.mask (observation q ph.1)) 3
        (fun ph _ => three_completions raw geom hg unit _ _)
    simpa [markedNeighbours,Prefix,pow_two,Nat.add_comm,Nat.mul_comm,Nat.mul_left_comm] using h
  · calc
      _ < 3*(2*nOrd+4)^2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (by decide)
      _ = _ := by ring

omit [NeZero M] in
theorem degree_unit_of_padding (odd : Odd nOrd) (pad : Nat.ModEq ((nOrd+2)*nOrd) M (nOrd+2)) :
    IsUnit (nOrd : ZMod M) := by
  apply (ZMod.isUnit_iff_coprime ..).2
  have h := pad.of_dvd (dvd_mul_left nOrd (nOrd+2))
  change nOrd.gcd M = 1
  rw [Nat.gcd_comm, h.gcd_eq, Nat.add_comm nOrd 2, Nat.gcd_add_self_left]
  exact Nat.coprime_two_left.mpr odd

end Round4.Catalogue
