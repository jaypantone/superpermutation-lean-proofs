import Round4.LiteralScreen
namespace Round4.GuardSampling
open Finset Real Round4.Catalogue Round4.RendererRanks
open CoefficientTwoPrecision StationaryCircle StationaryUpdate
variable {α : Type} [DecidableEq α] {M d r h h' : Nat} [NeZero M]

/-- Projecting a shared resident to its current *bare* translated slot
costs one binary step. All other stationary names are literal background
guards, with their actual placement coordinates. -/
theorem shared_stationary_ranks (F G : Frame α d M)
    (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape)
    (anchor : F.bg 0=G.bg 0) (collision : F.literal.IsRotated G.literal)
    (i j : Fin (d+2)) (common : F.res j=G.res i) (sites : Fin (d+2) → Fin M)
    (others : ∀ l, l≠i → F.bg (sites l)=G.res l) :
    RankComparison G.shape
      (fun l => if l=i then ((F.shape j).val:ZMod M)+F.shift else (sites l).val)
      (52*⌈√(r:ℝ)⌉₊+10) := by
  let y (l : Fin (d+2)) : ZMod M := if l=i then ((F.shape j).val:ZMod M)+F.shift else (sites l).val
  have each (l) : ∃ e : ℤ, |e|≤52*⌈√(r:ℝ)⌉₊+10 ∧ y l=(G.cuts l).val+e := by
    have memG := (mem_block G.bg G.res G.cuts (G.cuts l) (G.res l)).mpr (Or.inl ⟨l,rfl,rfl⟩)
    by_cases shared : l=i
    · subst l
      have memF := (mem_block F.bg F.res F.cuts (F.cuts j) (G.res i)).mpr (Or.inl ⟨j,rfl,common⟩)
      obtain ⟨e,small,eq⟩ := compare_sites F G rf rg bf bg anchor collision _ _ _ memF memG
      refine ⟨e-(F.phase j).toNat,?_,?_⟩
      · have := abs_le.mp small; rw [abs_le]
        cases F.phase j <;> simp <;> omega
      · change (if i=i then _ else _) = _
        rw [ite_eq_left rfl,F.cuts_value] at *; push_cast; linear_combination eq
    · have memF := (mem_block F.bg F.res F.cuts (sites l) (G.res l)).mpr (Or.inr (others l shared).symm)
      obtain ⟨e,small,eq⟩ := compare_sites F G rf rg bf bg anchor collision _ _ _ memF memG
      exact ⟨e,by omega,by simpa only [y,ite_eq_right shared] using eq⟩
  choose e small eq using each
  exact ⟨G.shift,G.phase,e,small,fun l => by simpa only [G.cuts_value] using eq l⟩

/-- Equation (5) before the guard coefficients are collected. At the
marked shared name the time coefficient is 1-k, otherwise it is one. -/
theorem shared_stationary_gate (F G : Frame α d M)
    (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape) (hr : 4096≤r) (roles : d+3=r)
    (anchor : F.bg 0=G.bg 0) (collision : F.literal.IsRotated G.literal)
    (i j : Fin (d+2)) (common : F.res j=G.res i) (sites : Fin (d+2) → Fin M)
    (others : ∀ l, l≠i → F.bg (sites l)=G.res l) :
    let t := ((F.shape j).val:ZMod M)+F.shift
    let a : ZMod M := if i=0 then 1-(d+2:Nat) else 1
    a*t + (∑ l∈univ.erase i, ((sites l).val:ZMod M)) -
      (if i=0 then 0 else ((d+2:Nat):ZMod M)*(sites 0).val) ∈ signedBox M (112*r*⌈√(r:ℝ)⌉₊) := by
  let t := ((F.shape j).val:ZMod M)+F.shift
  let y (l : Fin (d+2)) : ZMod M := if l=i then t else (sites l).val
  have gate := scalar_of_ranks rg hr roles (shared_stationary_ranks F G rf rg bf bg anchor collision i j common sites others)
  change (∑ l, y l)-((d+2:Nat):ZMod M)*y 0 ∈ _ at gate
  have s : ∑ l, y l = (∑ l∈univ.erase i, ((sites l).val:ZMod M))+t := by
    rw [← sum_erase_add (s := univ) y (mem_univ i)]
    have equal : ∀ l∈univ.erase i, y l=((sites l).val:ZMod M) := fun l hl => ite_eq_right (ne_of_mem_erase hl)
    rw [sum_congr rfl equal]; simp [y]
  rw [s] at gate
  dsimp only
  by_cases atMark : i=0
  · subst i
    simp only [y,t,ite_true,sub_zero] at gate ⊢
    convert gate using 1; ring
  · simpa [y,t,atMark,Ne.symm atMark,add_comm] using gate

end Round4.GuardSampling
