import Round4.LabelledGate

namespace Round4.AffineBlocks
open Finset Real Round4.Catalogue Round4.GuardSampling Round4.RendererRanks Round4.GuardPatterns
variable {K α : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α]
variable {d M m r h T : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- The neighbours of a current affine block. A neighbour has exactly one
shared index, hence exactly one fixed indexing of its private guards. -/
abbrev Neighbour (x : Fin (d+3) ≃ Option K) (a : Line K) :=
  {b : Line K // b≠a ∧ ∃ u, point x b u∈block x a}

noncomputable def sharedIndex {x : Fin (d+3) ≃ Option K} {a : Line K}
    (b : Neighbour x a) := b.property.2.choose

omit [Fintype K] in
private theorem on_current {x : Fin (d+3) ≃ Option K} {a : Line K} (b : Neighbour x a) (z : Fin (d+3)) :
    point x b.val z∈block x a ↔ z=sharedIndex b := by
  have shared := b.property.2.choose_spec
  change point x b.val (sharedIndex b)∈block x a at shared
  refine ⟨fun hz => ?_,fun eq => eq ▸ shared⟩
  have inB (u) : point x b.val u∈block x b.val := mem_map.mpr ⟨u,mem_univ _,rfl⟩
  apply (point x b.val).injective
  exact card_le_one.mp (overlap x a b.val (Ne.symm b.property.1)) _
    (mem_inter.mpr ⟨hz,inB _⟩) _ (mem_inter.mpr ⟨shared,inB _⟩)

noncomputable def privateGuards {x : Fin (d+3) ≃ Option K} {a : Line K} (b : Neighbour x a) :
    Fin (d+2) ↪ Guards x a where
  toFun z := ⟨point x b.val ((sharedIndex b).succAbove z),mem_compl.mpr (fun h =>
    (sharedIndex b).succAbove_ne z ((on_current b _).mp h))⟩
  inj' := fun _ _ eq => (sharedIndex b).succAbove_right_injective
    ((point x b.val).injective (congrArg Subtype.val eq))

theorem neighbour_count (x : Fin (d+3) ≃ Option K) (a : Line K) :
    Fintype.card (Neighbour x a) ≤ (d+3)*Fintype.card K := by
  classical
  rw [Fintype.card_subtype]
  apply (card_le_card _).trans (meeting_card x a)
  intro b hb
  obtain ⟨_,_,u,hu⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_univ _,point x b u,mem_inter.mpr
    ⟨hu,mem_map.mpr ⟨u,mem_univ _,rfl⟩⟩⟩

/-- An actual equal pair of rendered rows, with its mobile and mark read
from the labels on the foreign affine line. The current shape is fixed
throughout the experiment. The guard draw and the literal frames may
vary. The time window includes its starting point. -/
def StationaryWindowHit (x : Fin (d+3) ≃ Option K) (a : Line K) (b : Neighbour x a)
    (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h T : Nat) (t₀ : ZMod M)
    (w : Guards x a ↪ Sites M) (c : GuardPatterns.Choice (Fin (d+2))) : Prop :=
  ∃ (F G : Frame α d M) (roles : Option (Fin (d+2)) ≃ Fin (d+3)) (i j : Fin (d+2)) (δ : ℤ),
    F.shape=q ∧ RawGeometry r h F.shape ∧ RawGeometry r h G.shape ∧
    BalancedShape r F.shape ∧ BalancedShape r G.shape ∧ F.bg 0=G.bg 0 ∧
    F.literal.IsRotated G.literal ∧ F.res j=G.res i ∧
    roles (some i)=sharedIndex b ∧ F.shift=t₀+δ ∧ |δ|≤(T:ℤ) ∧
    (∀ p, F.bg (site w p)=embed p.val) ∧ (∀ z, G.label z=embed (point x b.val (roles z))) ∧
    finSuccEquiv' (sharedIndex b) (roles none)=some c.mobile ∧
    finSuccEquiv' (sharedIndex b) (roles (some 0))=c.mark

omit [DecidableEq α] in
/-- Every collision whose shared letter is a resident on both sides has
a canonical private mobile and mark in the window experiment. -/
theorem records_stationary (x : Fin (d+3) ≃ Option K) (a : Line K) (b : Neighbour x a)
    (embed : Point (d+3) K ↪ α) (w : Guards x a ↪ Sites M) (F G : Frame α d M)
    (roles : Option (Fin (d+2)) ≃ Fin (d+3)) (i j : Fin (d+2)) (δ : ℤ) (t₀ : ZMod M)
    (rf : RawGeometry r h F.shape) (rg : RawGeometry r h G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape)
    (anchor : F.bg 0=G.bg 0) (col : F.literal.IsRotated G.literal) (common : F.res j=G.res i)
    (onLine : point x b.val (roles (some i))∈block x a)
    (time : F.shift=t₀+δ) (span : |δ|≤(T:ℤ))
    (guards : ∀ p, F.bg (site w p)=embed p.val) (labels : ∀ z, G.label z=embed (point x b.val (roles z))) :
    ∃ c, StationaryWindowHit x a b embed F.shape r h T t₀ w c := by
  have shared := (on_current b _).mp onLine
  let e := roles.trans (finSuccEquiv' (sharedIndex b))
  have si : e (some i)=none := by simp [e,shared]
  cases mob : e none with
  | none => exact False.elim (Option.some_ne_none i (e.injective (si.trans mob.symm)))
  | some u =>
    let c : GuardPatterns.Choice (Fin (d+2)) :=
      ⟨u,e (some 0),fun eq => Option.some_ne_none _ (e.injective (eq.trans mob.symm))⟩
    exact ⟨c,F,G,roles,i,j,δ,rfl,rf,rg,bf,bg,anchor,col,common,shared,time,span,guards,labels,mob,rfl⟩

private theorem hit_gate (x : Fin (d+3) ≃ Option K) (a : Line K) (b : Neighbour x a)
    (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (t₀ : ZMod M)
    (w : Guards x a ↪ Sites M) (c : GuardPatterns.Choice (Fin (d+2))) (hr : 4096≤r) (rk : d+3=r)
    (hit : StationaryWindowHit x a b embed q r h T t₀ w c) :
    ∃ j, windowGate (privateGuards b) (fun p : GuardPatterns.Choice (Fin (d+2)) × Fin (d+2) =>
      (timeCoeff (d+2) p.1:ZMod M)*(t₀+((q p.2).val:ZMod M))) (d+2) (112*r*⌈√(r:ℝ)⌉₊) T w c j := by
  obtain ⟨F,G,roles,i,j,δ,rfl,rf,rg,bf,bg,anchor,col,common,shared,time,span,guards,labels,mob,mark⟩ := hit
  let e := roles.trans (finSuccEquiv' (sharedIndex b))
  refine ⟨j,labelled_window_gate (privateGuards b) w F G rf rg bf bg hr rk anchor col i j common
    e c (by simp [e,shared]) mob mark (fun l u eq => ?_) t₀ δ time span⟩
  change finSuccEquiv' (sharedIndex b) (roles (some l))=some u at eq
  have idx := finSuccEquiv'_eq_some.mp eq
  rw [guards]; change embed (point x b.val ((sharedIndex b).succAbove u))=G.label (some l)
  rw [labels,idx]

set_option maxHeartbeats 600000 in
/-- Equation (6), for actual literal collisions anywhere in the M windows
and on any affine neighbour. It uses the same full guard injection as
the disjoint/shared-mobile deletion. -/
theorem window_collision_budget (x : Fin (d+3) ≃ Option K) (a : Line K) (embed : Point (d+3) K ↪ α)
    (q : Shape (d+1) M) (stage : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (short : M≤2*m) (hr : 4096≤r) (rk : d+3=r) (span : T≤112*r*⌈√(r:ℝ)⌉₊) :
    let Ω := Guards x a ↪ Sites M
    let choices (w : Ω) b t := univ.filter (StationaryWindowHit x a b embed q r h T t w)
    let bad := (univ : Finset Ω).filter (fun w => ∃ b t, 256<(choices w b t).card)
    m^15*bad.card ≤ 2*(r*Fintype.card K)*(16*r^3*(112*r*⌈√(r:ℝ)⌉₊))^16*Fintype.card Ω := by
  classical
  intro Ω choices bad
  let B := 112*r*⌈√(r:ℝ)⌉₊
  let E (p : Neighbour x a × ZMod M) := (univ : Finset Ω).filter fun w => 256<(choices w p.1 p.2).card
  have cover : bad ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨b,t,hit⟩ := (mem_filter.mp hw).2
    exact mem_biUnion.mpr ⟨(b,t),mem_univ _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have pB : 1≤⌈√(r:ℝ)⌉₊ := by
    have pos : 0<Real.sqrt (r:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<r by omega))
    exact Nat.ceil_pos.mpr pos
  have wide : 32*r+3≤2*B := by
    dsimp [B]; nlinarith [Nat.mul_le_mul_left (112*r) pB]
  have each (p : Neighbour x a × ZMod M) : m^16*(E p).card≤(16*r^3*B)^16*Fintype.card Ω := by
    let off (z : GuardPatterns.Choice (Fin (d+2)) × Fin (d+2)) :=
      (timeCoeff (d+2) z.1:ZMod M)*(p.2+((q z.2).val:ZMod M))
    apply le_trans _ (window_loss (privateGuards p.1) off stage mp (r := r) (k := d+2) (B := B) (T := T) (by simp; omega)
      (by simp; omega) (by omega) (by omega) span wide)
    apply Nat.mul_le_mul_left; apply card_le_card; intro w hw
    have big : 256<(choices w p.1 p.2).card := (mem_filter.mp hw).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,big.trans_le (card_le_card ?_)⟩
    intro c hc
    simp only [mem_filter,mem_univ,true_and]
    exact hit_gate x a p.1 embed q p.2 w c hr rk (mem_filter.mp hc).2
  have sum : m^16*bad.card ≤ Fintype.card (Neighbour x a × ZMod M)*((16*r^3*B)^16*Fintype.card Ω) := by
    calc
      _ ≤ m^16*(∑ p, (E p).card) := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
      _ ≤ ∑ _p : Neighbour x a × ZMod M, ((16*r^3*B)^16*Fintype.card Ω) := by rw [mul_sum]; exact sum_le_sum (fun i _ => each i)
      _ = _ := by simp
  have idx : Fintype.card (Neighbour x a × ZMod M)≤(r*Fintype.card K)*(2*m) := by
    rw [Fintype.card_prod,ZMod.card,← rk]; exact Nat.mul_le_mul (neighbour_count x a) short
  apply Nat.le_of_mul_le_mul_left _ mp
  calc
    _ = m^16*bad.card := by ring
    _ ≤ _ := sum.trans (Nat.mul_le_mul_right _ idx)
    _ = _ := by ring

end Round4.AffineBlocks
