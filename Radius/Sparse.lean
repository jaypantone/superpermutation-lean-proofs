import Radius.Lines
import Radius.OneLine

variable [Wave.Plan]

namespace Radius
open Finset Round4 Round4.Catalogue Round4.AffineBlocks Round4.GuardPatterns Round4.GuardSampling
open Round4.RendererRanks Round4.PeriodicRepair

variable {K α : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α]
variable {M d r h : ℕ} [NeZero M] [NeZero r]
variable {x : Fin (d+3) ≃ Option K} {a : Line K}
attribute [local instance 10] Classical.propDecidable

omit [DecidableEq α] in
theorem sparse (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (raw : RawGeometry r h q) (mild : Crest.Mild r q)
    (big : Wave.floor≤r) (dr : d+3=r) (ev : Even (d+2)) (div : r ∣ M)
    (deep : horizon r+1 ≤ M) (gp : 0<h-1)
    (role : Neighbour x a → Option Nat) (slot : Fin (d+2) → Nat) (w : Guards x a ↪ Sites M)
    (cat : Neighbour x a → Finset (Shape (d+1) M)) (z : Neighbour x a → ZMod r)
    (mono : ∀ b v, v ∈ cat b → RawGeometry r h v ∧ tint r v = z b)
    (ord : SlotOrder r slot)
    (fewChoices : ∀ b t z, (alarms r q t z role slot w b).card≤Wave.depth^2)
    (fewBlocks : ∀ t base, (univ.filter (relevant r h q t base role slot w z)).card≤Wave.few)
    (few : ∀ b t, (nearPairs (horizon r) (placed q t) (fun l => site w (privateGuards b l))).card ≤ 10) :
    Light (stationaryFlags embed q r h role slot w cat) r := by
  classical
  intro start base
  let blocks := univ.filter (relevant r h q start base role slot w z)
  let choices (b : Neighbour x a) := alarms r q start base role slot w b
  choose D size covers using fun (b : Neighbour x a) c =>
    one_choice (embed := embed) big dr ev div deep gp raw mild start (few b start) ⟨z b,mono b⟩ c role slot
  let pack b := (choices b).biUnion (D b)
  refine ⟨blocks.biUnion pack,?_,?_⟩
  · have price (b) (_ : b∈blocks) : (pack b).card≤Wave.depth^2*(64*90112) :=
      (card_biUnion_le_card_mul (choices b) _ (64*90112) fun c _ => size b c).trans
        (Nat.mul_le_mul_right _ (fewChoices b start base))
    exact ((card_biUnion_le_card_mul blocks pack _ price).trans
      (Nat.mul_le_mul_right _ (fewBlocks start base))).trans (by unfold allowance Wave.errors; exact (mul_assoc _ _ _).ge)
  · intro e he small el
    obtain ⟨b,j,c,eq,⟨H⟩⟩ := (mem_stationaryFlags ..).mp he
    let δ : ℤ := (e.1-start).val
    have time : e.1=start+(δ:ZMod M) := by dsimp [δ]; push_cast; rw [ZMod.natCast_zmod_val]; abel
    have span : |δ|≤(horizon r:ℤ) := by
      rw [show |δ|=((e.1-start).val:ℤ) from abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast small
    have room : 2*((horizon r:ℤ)+1)≤6*((1000000*r:Nat):ℤ)+20 := by
      have le := (scales big).2.2
      exact_mod_cast (show 2*(horizon r+1)≤6*(1000000*r)+20 by omega)
    have hit := H.localHit (by have := Wave.giant big; omega) start δ time span room
    rw [eq] at el
    obtain ⟨v,mem,one⟩ := H.decoded
    obtain ⟨geom,stamp⟩ := mono _ _ mem
    have qual := qualifying (few b start) small el geom one
    rw [stamp] at qual
    obtain ⟨l,hl⟩ := slot_hit ord (role:=role b) (j:=j) ((eligible_iff base _ small).mp el)
    have long : |δ| ≤ ((2^60*r:ℕ):ℤ) := span.trans (by exact_mod_cast narrow big)
    have bb : b∈blocks := mem_filter.mpr ⟨mem_univ _,l,c.mobile,by rw [hl]; exact hit,by rw [hl]; exact qual⟩
    have cc : c∈choices b := mem_filter.mpr ⟨mem_univ _,l,δ,long,by rw [hl]; exact H.native start δ time span room⟩
    rw [eq]
    exact mem_biUnion.mpr ⟨b,bb,mem_biUnion.mpr ⟨c,cc,covers b c e.1 j small H⟩⟩

end Radius
