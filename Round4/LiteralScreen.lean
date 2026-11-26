import Round4.PhysicalRanks

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue Round4.RendererRanks
open CoefficientTwoPrecision StationaryCircle StationaryUpdate
variable {α O : Type} [DecidableEq α] [Fintype O] {M d r h : Nat} [NeZero M]

attribute [local instance 10] Classical.propDecidable

theorem sharp_le_coarse (hr : 4096≤r) : 52*⌈√(r:ℝ)⌉₊+10 ≤ r := by
  have rbig : (4096:ℝ)≤r := by exact_mod_cast hr
  have sq := sq_sqrt (show 0≤(r:ℝ) by positivity)
  have big : 64 ≤ √(r:ℝ) := by nlinarith [sqrt_nonneg (r:ℝ)]
  have ceil := Nat.ceil_lt_add_one (sqrt_nonneg (r:ℝ))
  have goal : 52*(⌈√(r:ℝ)⌉₊:ℝ)+10≤r := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (sqrt_nonneg (r:ℝ))]
  exact_mod_cast goal

/-- Concrete collision between two physical envelopes. The other frame's
residents are the indicated named background guards of this frame. -/
theorem literal_disjoint_tests (F G : Frame α d M) {h' : Nat}
    (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape) (hr : 4096≤r) (roles : d+3=r)
    (anchor : F.bg 0=G.bg 0) (collision : F.literal.IsRotated G.literal)
    (y : Fin (d+2) → Fin M) (names : ∀ i, F.bg (y i)=G.res i) :
    (∀ j : Fin (d+1), ((y j.succ).val:ZMod M) ∉ precedingArc (y 0).val (h-4*r)) ∧
      (∑ i, ((y i).val:ZMod M))-((d+2:Nat):ZMod M)*(y 0).val ∈ signedBox M (112*r*⌈√(r:ℝ)⌉₊) := by
  have per (i) : ∃ e : ℤ, |e|≤52*⌈√(r:ℝ)⌉₊+10 ∧ ((y i).val:ZMod M)=(G.cuts i).val+e := by
    obtain ⟨e,small,eq⟩ := compare_sites F G rf rg bf bg anchor collision (y i) (G.cuts i) (G.res i)
      ((mem_block ..).mpr (Or.inr (names i).symm)) ((mem_block ..).mpr (Or.inl ⟨i,rfl,rfl⟩))
    exact ⟨e,by omega,eq⟩
  choose e small eq using per
  have ranks (W : Nat) (w : 52*⌈√(r:ℝ)⌉₊+10≤W) :
      RankComparison G.shape (fun i => ((y i).val:ZMod M)) W := by
    refine ⟨G.shift,G.phase,e,fun i => (small i).trans (by exact_mod_cast w),?_⟩
    intro i; simpa only [G.cuts_value] using eq i
  exact ⟨arc_of_ranks rg (by omega) (ranks _ (sharp_le_coarse hr)),scalar_of_ranks rg hr roles (ranks _ le_rfl)⟩

def guardSite (w : GuardDraw O d M) (i : O ⊕ Fin (d+1)) : Fin M :=
  ⟨(w i).val.val,(w i).val.val_lt⟩

/-- The foreign roles, phases, shape, and mobile gap may all vary after
the guard placement is known. Only the named mark and the set of ordinary
foreign guards are fixed by this choice. -/
def LiteralHit (α : Type) {O : Type} [Fintype O] {d M : Nat} [NeZero M]
    (r h : Nat) (w : GuardDraw O d M) (mark : O) : Prop :=
  ∃ (F G : Frame α d M) (orderOrd : Equiv.Perm (Fin (d+1))),
    RawGeometry r h F.shape ∧ RawGeometry r h G.shape ∧ BalancedShape r F.shape ∧
    BalancedShape r G.shape ∧ F.bg 0=G.bg 0 ∧ F.literal.IsRotated G.literal ∧
    F.bg (guardSite w (.inl mark))=G.res 0 ∧ ∀ j, F.bg (guardSite w (.inr (orderOrd j)))=G.res j.succ

theorem literal_hit_projected (hr : 4096≤r) (roles : d+3=r) (w : GuardDraw O d M) (mark : O)
    (hit : LiteralHit α r h w mark) : w ∈ projectedGuards O d M mark (h-4*r) (112*r*⌈√(r:ℝ)⌉₊) := by
  classical
  obtain ⟨F,G,orderOrd,rf,rg,bf,bg,anchor,collide,marked,names⟩ := hit
  let y : Fin (d+2) → Fin M := Fin.cons (guardSite w (.inl mark)) (fun j => guardSite w (.inr (orderOrd j)))
  have named : ∀ i, F.bg (y i)=G.res i := Fin.cases marked names
  obtain ⟨empty,scalar⟩ := literal_disjoint_tests F G rf rg bf bg hr roles anchor collide y named
  have site (i : O ⊕ Fin (d+1)) : ((guardSite w i).val:ZMod M)=(w i).val := ZMod.natCast_zmod_val _
  have z : ((y 0).val:ZMod M)=(w (.inl mark)).val := site _
  have tail (j) : ((y j.succ).val:ZMod M)=(w (.inr (orderOrd j))).val := site _
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := orderOrd.surjective i
    simpa only [tail,z] using empty j
  · rw [Fin.sum_univ_succ,z] at scalar
    simp_rw [tail] at scalar
    rwa [Equiv.sum_comp orderOrd (fun i => (w (.inr i)).val)] at scalar

/-- A literal collision in any of the named disjoint choices satisfies
the manuscript's probability bound under the one original placement law. -/
theorem literal_collision_budget {C Ω : Type} [Fintype Ω] [DecidableEq Ω] {J G m : Nat}
    (s : SampleScale r M d h J) (tot : G=Fintype.card O+d+1) (stage : M=m+G) (mp : 0<m)
    (overhead : (r:ℝ)*(4*r+G+2)/M ≤ 0.009) (D : Nat) (choices : Finset C)
    (count : choices.card ≤ D^2*r^2) (order : C → Ω ≃ GuardDraw O d M) (mark : C → O) :
    let hits := {w ∈ (univ : Finset Ω) | ∃ c∈choices, LiteralHit α r h (order c w) (mark c)}
    (m:ℝ)*hits.card ≤ 80*(D:ℝ)^2*(r:ℝ)^2*√(r:ℝ)*Fintype.card Ω := by
  classical
  intro hits
  let P (c : C) := projectedGuards O d M (mark c) (h-4*r) (112*r*⌈√(r:ℝ)⌉₊)
  have sub : hits ⊆ choices.biUnion fun c => (P c).image (order c).symm := by
    intro w hw; obtain ⟨c,hc,lit⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨_,literal_hit_projected s.roles s.labels _ _ lit,(order c).symm_apply_apply w⟩⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (by positivity)).trans
    (projected_guard_budget s tot stage mp overhead D choices count order mark)

end Round4.GuardSampling
