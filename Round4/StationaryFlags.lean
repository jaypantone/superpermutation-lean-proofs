import Round4.FlagWindows
import Round4.FlagBudget

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.RendererRanks Round4.GuardPatterns Round4.GuardSampling Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals
variable {K α Θ : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α] [Fintype Θ]
variable {M m d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable
variable {x : Fin (d+3) ↪ K} {a : Line K}

noncomputable def stationaryFlags (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : Nat)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (w : Guards x a ↪ Sites M)
    (cat : Neighbour x a → Finset (Shape (d+1) M)) : Finset (ZMod M × Flag) :=
  ((univ : Finset (ZMod M × Neighbour x a × Fin (d+2))).filter (fun p =>
    ∃ c, Nonempty (FlagWitness p.2.1 embed q r h w (cat p.2.1) p.1 p.2.2 c))).image
    (fun p => (p.1,(role p.2.1,slot p.2.2)))

theorem mem_stationaryFlags (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : Nat)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (w : Guards x a ↪ Sites M)
    (cat : Neighbour x a → Finset (Shape (d+1) M)) (e : ZMod M × Flag) :
    e∈stationaryFlags embed q r h role slot w cat ↔ ∃ b j c, e.2=(role b,slot j) ∧
      Nonempty (FlagWitness b embed q r h w (cat b) e.1 j c) := by
  constructor
  · intro mem; obtain ⟨⟨t,b,j⟩,ok,rfl⟩ := mem_image.mp mem
    obtain ⟨c,W⟩ := (mem_filter.mp ok).2
    exact ⟨b,j,c,rfl,W⟩
  · rintro ⟨b,j,c,eq,W⟩
    exact mem_image.mpr ⟨(e.1,b,j),mem_filter.mpr ⟨mem_univ _,c,W⟩,Prod.ext rfl eq.symm⟩

theorem stationary_pad_budget (embed : Point (d+3) K ↪ α) (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (room : (d+2)^4≤m)
    (wide : (r:ℝ)*(4*r+2*0+Fintype.card (Guards x a)+2)/M≤0.25)
    (q : Shape (d+1) M) (rawQ : RawGeometry r h q) (stock : Finset (Shape (d+1) M))
    (cat : Θ → Finset (Shape (d+1) M)) (subset : ∀ θ, cat θ⊆stock)
    (geom : ∀ v∈stock, GapShape (h-1) v) (gp : 0<h-1) (size : 2*(d+2)<M)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) :
    let Ω := (Guards x a ↪ Sites M) × (Neighbour x a → Θ)
    let flags (w : Ω) := stationaryFlags embed q r h role slot w.1 (fun b => cat (w.2 b))
    let bad := (univ : Finset Ω).filter (fun w => M<100*r*(forbiddenCuts (flags w) 393).card)
    m*bad.card≤2^28*(r*Fintype.card K)*r^3*Fintype.card Ω := by
  intro Ω flags bad
  apply flag_budget s st mp room wide q rawQ stock cat subset geom gp size marg role slot flags
  intro w e he
  obtain ⟨b,j,c,eq,⟨H⟩⟩ := (mem_stationaryFlags ..).mp he
  have space : 2*((0:Nat)+1:ℤ)≤6*((1000000*r^2:Nat):ℤ)+20 := by
    have hp : 0≤((1000000*r^2:Nat):ℤ) := by positivity
    omega
  exact ⟨b,j,c.mobile,eq,H.localHit s.roles e.1 0 (by simp) (by simp) space,H.decoded⟩

/-- Survivors of equations (6) and (7) give the local interval cover on
the very same flags whose individual padded times were paid for in d₅. -/
theorem stationary_window_cover (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M)
    (hr : 4096≤r) (rk : d+3=r) (stage : 1000000000000*r^6≤M)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (w : Guards x a ↪ Sites M)
    (cat : Neighbour x a → Finset (Shape (d+1) M))
    (fewChoices : ∀ b t, (univ.filter (StationaryWindowHit x a b embed q r h (6500*r) t w)).card≤13)
    (fewBlocks : ∀ t, (univ.filter (fun b => ∃ j u, possibleMobile q t b j u h r (6500*r) w)).card≤15) :
    WindowCover (stationaryFlags embed q r h role slot w cat) (6500*r) (32*r) 195 := by
  classical
  apply cover_of_codes (C := Neighbour x a × Choice (Fin (d+2)))
  intro start
  let blocks := univ.filter (fun b => ∃ j u, possibleMobile q start b j u h r (6500*r) w)
  let choices (b) := univ.filter (StationaryWindowHit x a b embed q r h (6500*r) start w)
  let lift (b : Neighbour x a) := (choices b).image (fun c => (b,c))
  let sees (p : Neighbour x a × Choice (Fin (d+2))) (e : ZMod M × Flag) :=
    ∃ j, e.2=(role p.1,slot j) ∧ Nonempty (FlagWitness p.1 embed q r h w (cat p.1) e.1 j p.2)
  refine ⟨blocks.biUnion lift,sees,?_,?_,?_⟩
  · have price (b) (_ : b∈blocks) : (lift b).card≤13 := card_image_le.trans (fewChoices b start)
    exact (card_biUnion_le_card_mul blocks lift 13 price).trans (Nat.mul_le_mul_right 13 (fewBlocks start))
  · intro e he small; obtain ⟨b,j,c,eq,⟨H⟩⟩ := (mem_stationaryFlags ..).mp he
    let δ : ℤ := (e.1-start).val
    have time : e.1=start+(δ:ZMod M) := by dsimp [δ]; push_cast; rw [ZMod.natCast_zmod_val]; abel
    have span : |δ|≤((6500*r:Nat):ℤ) := by rw [show |δ|=((e.1-start).val:ℤ) from abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast small
    have hit := H.localHit hr start δ time span (FlagWitness.window_room hr)
    have bb : b∈blocks := mem_filter.mpr ⟨mem_univ _,j,c.mobile,hit⟩
    have cc : c∈choices b := mem_filter.mpr ⟨mem_univ _,H.inWindow start δ time span⟩
    exact ⟨(b,c),mem_biUnion.mpr ⟨b,bb,mem_image.mpr ⟨c,cc,rfl⟩⟩,j,eq,⟨H⟩⟩
  · rintro ⟨b,c⟩ _ e _ es ⟨j,eq,⟨H⟩⟩ f _ fs ⟨j',eq',⟨G⟩⟩
    obtain ⟨same,dist⟩ := H.same_window G hr rk stage start es fs
    exact ⟨by rw [eq,eq',same],dist⟩

end Round4.AffineBlocks

