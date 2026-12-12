import Wave.Plan
import Radius.Calendar
import Crest.Occupancy
import Round4.StationaryFlags

namespace Radius
open Finset Round4 Round4.Catalogue Round4.AffineBlocks Round4.GuardPatterns Round4.GuardSampling
open Round4.RendererRanks Round4.PeriodicRepair

variable [Wave.Plan]

abbrev period : ℕ := 4*Wave.U+1
abbrev modulus : ℕ := period^2
abbrev delays : ℕ := Wave.U
abbrev allowance : ℕ := Wave.errors
abbrev horizon (_r : ℕ) : ℕ := 256*Wave.U^2
abbrev width (_r : ℕ) : ℕ := 32*Wave.U^2
abbrev spanCount : ℕ := Wave.reach

variable {K α : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α]
variable {M d r h : ℕ} [NeZero M]

/-- A test uses only a short cyclic interval of candidate slots.
Its choice of interval can depend on the line, time and initial phase. -/
def inBand (z : ZMod r) (f : Flag) : Prop :=
  ∃ t : Fin spanCount,
    ((f.2+1:ℕ):ZMod r)=(PositiveParking.roleIndex f.1:ZMod r)+z+t.val

noncomputable def eligible (r : ℕ) (base : ZMod r) (f : Flag) : Finset (ZMod r) := by
  classical
  exact if inBand base f then (range (horizon r+1)).image (fun t : ℕ => (t:ZMod r)) else ∅

theorem eligible_card (base : ZMod r) (f : Flag) :
    (eligible r base f).card ≤ spanCount := by
  classical
  unfold eligible; split
  · exact card_image_le.trans ((card_range _).trans_le (by dsimp [horizon,spanCount,Wave.reach]; nlinarith [Wave.up]))
  · simp

theorem eligible_iff (base : ZMod r) (f : Flag) {t : ℕ} (ht : t≤horizon r) :
    (t:ZMod r)∈eligible r base f ↔ inBand base f := by
  classical
  unfold eligible; split
  · next h => exact iff_of_true (mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩) h
  · next h => simp [h]

def SlotOrder (r : ℕ) (slot : Fin (d+2) → ℕ) :=
  Function.Injective (fun j => ((slot j+1:ℕ):ZMod r))

theorem reversed (dr : d+3=r) [NeZero r] :
    SlotOrder r (fun j : Fin (d+2) => j.rev.val) := by
  intro i j e
  have p := congrArg ZMod.val e
  dsimp only at p
  rw [ZMod.val_natCast_of_lt (by omega : i.rev.val+1<r),
      ZMod.val_natCast_of_lt (by omega : j.rev.val+1<r)] at p
  apply Fin.ext
  simp only [Fin.val_rev] at p; omega

noncomputable def slotFor (slot : Fin (d+2) → ℕ) (z : ZMod r) (role : Option ℕ) (t : Fin spanCount) :
    Fin (d+2) := by
  classical
  exact if e : ∃ j, ((slot j+1:ℕ):ZMod r)=(PositiveParking.roleIndex role:ZMod r)+z+t.val then
    Classical.choose e else 0

theorem slot_hit {slot : Fin (d+2) → ℕ} (ord : SlotOrder r slot)
    {z : ZMod r} {role : Option ℕ} {j : Fin (d+2)} (hit : inBand z (role,slot j)) :
    ∃ t, slotFor slot z role t=j := by
  obtain ⟨t,h⟩ := hit
  have e : ∃ j, ((slot j+1:ℕ):ZMod r)=(PositiveParking.roleIndex role:ZMod r)+z+t.val := ⟨j,h⟩
  refine ⟨t,?_⟩
  rw [slotFor,dite_eq_left e]
  apply ord
  exact (Classical.choose_spec e).trans h.symm

def Light (flags : Finset (ZMod M × Flag)) (r : ℕ) : Prop :=
  ∀ (x : ZMod M) (base : ZMod r), ∃ D : Finset (ZMod r × Flag), D.card ≤ allowance ∧
    ∀ e∈flags, (e.1-x).val ≤ horizon r → ((e.1-x).val:ZMod r)∈eligible r base e.2 →
      (((e.1-x).val:ZMod r),e.2) ∈ D

def Mono (r h : ℕ) (cat : Finset (Shape (d+1) M)) : Prop :=
  ∃ z : ZMod r, ∀ v∈cat, RawGeometry r h v ∧ tint r v = z

theorem horizonSmall (big : Wave.floor≤r) : horizon r+2 ≤ r := by
  have h := Wave.size big
  dsimp [horizon,Wave.reach] at *
  omega

theorem narrow (big : Wave.floor≤r) : horizon r ≤ 2^60*r := by
  have := horizonSmall big; omega

theorem scales (big : Wave.floor≤r) :
    let B := 112*r*⌈Real.sqrt (r:ℝ)⌉₊
    horizon r ≤ B ∧ 2*B+r*horizon r≤2^68*Crest.broad r ∧
    2*(horizon r+1)+2 ≤ 6*(1000000*r)+20 := by
  intro B
  have sq : horizon r ≤ ⌈Real.sqrt (r:ℝ)⌉₊ := calc
    _ ≤ Round4.GuardSampling.allowanceLoss r := by
      have h := Wave.cap big
      dsimp [horizon,Wave.reach] at *
      omega
    _ ≤ _ := Nat.floor_le_ceil _
  have z := Nat.mul_le_mul_left r sq
  have h := horizonSmall big
  dsimp only [B,Crest.broad,Crest.root]
  refine ⟨?_,?_,?_⟩
  · have pos : 0<horizon r := by dsimp [horizon]; have := Wave.up; positivity
    nlinarith only [z,h,pos]
  · nlinarith only [z, Nat.zero_le (r*horizon r),Nat.zero_le r]
  · omega

attribute [local instance 10] Classical.propDecidable
variable {x : Fin (d+3) ≃ Option K} {a : Line K}
variable {embed : Point (d+3) K ↪ α} {q : Shape (d+1) M}
variable {w : Guards x a ↪ Sites M} {cat : Finset (Shape (d+1) M)}
variable {b : Neighbour x a} {c : Choice (Fin (d+2))}

theorem close_slots {B T : ℕ} {q : Shape (d+1) M} (i j : Fin (d+2))
    (a : ℤ) (size : (a.natAbs:ℤ)≤r)
    (t s y : ZMod M) (δ : ℤ) (times : t-s=δ) (span : |δ|≤(T:ℤ))
    (first : (a:ZMod M)*(t+((q i).val:ZMod M))+y ∈ signedBox M B)
    (last : (a:ZMod M)*(s+((q j).val:ZMod M))+y ∈ signedBox M B)
    (narrow : 2*(B:ℤ)+r*T≤2^68*(Crest.broad r:ℤ)) :
    (a:ZMod M)*(q i).val-(a:ZMod M)*(q j).val ∈ signedBox M (Crest.spread r) := by
  obtain ⟨b,small,diff⟩ := box_difference first last
  have bound : |b-a*δ|≤2^68*(Crest.broad r:ℤ) := by
    rw [Int.natCast_natAbs] at size
    have prod := mul_le_mul size span (abs_nonneg _) (by positivity : (0:ℤ)≤r)
    apply (abs_sub ..).trans; rw [abs_mul]; linarith
  have diff' : (a:ZMod M)*(q i).val-(a:ZMod M)*(q j).val=((b-a*δ:ℤ):ZMod M) := by
    push_cast; linear_combination diff - (a:ZMod M)*times
  rw [diff']
  exact mem_signedBox _ _ (by simpa only [Crest.spread,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using bound)

omit [DecidableEq α] in
theorem close_slot {t t' : ZMod M} {j j' : Fin (d+2)}
    (H : FlagWitness b embed q r h w cat t j c) (G : FlagWitness b embed q r h w cat t' j' c)
    (big : Wave.floor≤r) (rk : d+3=r) (start : ZMod M)
    (left : (t-start).val≤horizon r) (right : (t'-start).val≤horizon r) :
    (timeCoeff (d+2) c:ZMod M)*(q j).val-(timeCoeff (d+2) c:ZMod M)*(q j').val ∈
      signedBox M (Crest.spread r) := by
  have hr : 4096≤r := (by decide : 4096≤2^128).trans (Wave.giant big)
  let Δ : ℤ := ((t-start).val:ℤ)-(t'-start).val
  let a := timeCoeff (d+2) c
  have scalar : a=1 ∨ a=1-((d+2:Nat):ℤ) := by dsimp [a,timeCoeff]; split_ifs <;> simp
  have weight : a.natAbs≤r := by rcases scalar with e|e <;> rw [e] <;> omega
  have span : |Δ|≤(horizon r:ℤ) := by dsimp only [Δ]; rw [abs_le]; omega
  have time : t-t'=(Δ:ZMod M) := by dsimp [Δ]; push_cast; simp only [ZMod.natCast_zmod_val]; abel
  exact close_slots j j' a (by exact_mod_cast weight) t t' _ Δ time span
    (H.coarse hr rk) (G.coarse hr rk) (by exact_mod_cast (scales big).2.1)

omit [DecidableEq α] in
theorem fixed_slot [NeZero r]
    (big : Wave.floor≤r) (dr : d+3=r) (ev : Even (d+2)) (div : r ∣ M)
    (deep : horizon r + 1 ≤ M) (gp : 0<h-1) (raw : RawGeometry r h q)
    (start : ZMod M) (few : (nearPairs (horizon r) (placed q start)
      (fun l => site w (privateGuards b l))).card ≤ 10) (mono : Mono r h cat)
    (c : Choice (Fin (d+2))) (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) :
    ∀ (j₀ : Fin (d+2)), ∃ D : Finset (ZMod r × Flag), D.card ≤ 90112 ∧
      ∀ (t : ZMod M), (t-start).val ≤ horizon r →
        FlagWitness b embed q r h w cat t j₀ c →
        (((t-start).val:ZMod r),role b,slot j₀) ∈ D := by
  classical
  intro j₀
  let times := (univ : Finset (ZMod M)).filter (fun t => (t-start).val ≤ horizon r ∧
    Nonempty (FlagWitness b embed q r h w cat t j₀ c))
  let D := times.image (fun t => ((t-start).val:ZMod r))
  let full := D.image fun z => (z,role b,slot j₀)
  refine ⟨full,card_image_le.trans ?_,?_⟩
  case refine_2 =>
    intro t ht H
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,⟨H⟩⟩,rfl⟩,rfl⟩
  have lift (i : D) : ∃ t∈times, ((t-start).val:ZMod r)=i.val := mem_image.mp i.property
  choose t ok eq using lift
  let f (i : D) := (t i-start).val
  have small (i : D) : f i ≤ horizon r := (mem_filter.mp (ok i)).2.1
  have inj : Function.Injective (fun i => (f i:ZMod r)) := by
    intro i l he
    exact Subtype.ext ((eq i).symm.trans (he.trans (eq l)))
  let y := fun l => site w (privateGuards b l)
  have distinct : Function.Injective y := by
    intro i j e
    apply (privateGuards b).injective; apply w.injective; apply Subtype.ext
    apply ZMod.val_injective M; exact congrArg Fin.val e
  obtain ⟨z,mz⟩ := mono
  have tests (i : D) : ∃ v, RawGeometry r h v ∧ tint r v = z ∧
      SingleTime q (start+f i) j₀ c.mobile y v := by
    obtain ⟨H⟩ := (mem_filter.mp (ok i)).2.2
    obtain ⟨v,mem,one⟩ := H.decoded
    rw [show start+f i=t i by dsimp [f]; rw [ZMod.natCast_zmod_val]; abel]
    exact ⟨v,(mz v mem).1,(mz v mem).2,one⟩
  simpa only [Fintype.card_coe] using time_residues r deep raw start j₀ c.mobile distinct
    gp ev div (scales big).2.2 few f small inj z tests

omit [DecidableEq α] in
theorem one_choice [NeZero r]
    (big : Wave.floor≤r) (dr : d+3=r) (ev : Even (d+2)) (div : r ∣ M)
    (deep : horizon r + 1 ≤ M) (gp : 0<h-1) (raw : RawGeometry r h q) (mild : Crest.Mild r q)
    (start : ZMod M) (few : (nearPairs (horizon r) (placed q start)
      (fun l => site w (privateGuards b l))).card ≤ 10) (mono : Mono r h cat)
    (c : Choice (Fin (d+2))) (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) :
    ∃ D : Finset (ZMod r × Flag), D.card ≤ 64*90112 ∧
      ∀ (t : ZMod M) (j : Fin (d+2)), (t-start).val ≤ horizon r →
        FlagWitness b embed q r h w cat t j c →
        (((t-start).val:ZMod r),role b,slot j) ∈ D := by
  classical
  by_cases hit : ∃ t j, (t-start).val ≤ horizon r ∧ Nonempty (FlagWitness b embed q r h w cat t j c)
  case neg =>
    exact ⟨∅,by simp,fun t j ht H => False.elim (hit ⟨t,j,ht,⟨H⟩⟩)⟩
  obtain ⟨t₀,j₀,h₀,⟨H₀⟩⟩ := hit
  let k := (timeCoeff (d+2) c:ZMod M)
  let center := k*(q j₀).val
  let zone := univ.filter fun j => k*(q j).val-center ∈ signedBox M (Crest.spread r)
  have small : zone.card ≤ 64 := by
    have ok : k=1 ∨ k=-((d+1:ℕ):ZMod M) := by
      dsimp [k,timeCoeff]; split
      · exact Or.inr (by push_cast; ring)
      · exact Or.inl (by simp)
    dsimp only [zone]
    rcases ok with e|e
    · rw [e]; exact mild.1 center
    · rw [e]; exact mild.2 center
  choose D size covers using fixed_slot (embed:=embed) big dr ev div deep gp raw start few mono c role slot
  refine ⟨zone.biUnion D, (card_biUnion_le_card_mul _ _ 90112 (fun j _ => size j)).trans
    (Nat.mul_le_mul_right _ small),?_⟩
  intro t j ht H
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,close_slot H H₀ big dr start ht h₀⟩,covers j t ht H⟩
end Radius
