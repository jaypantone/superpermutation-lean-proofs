import Radius.Forecast

variable [Wave.Plan]

/-! A nominal block has a small set of troublesome phase corrections.
For each of the two boundaries we discard at most one delay per event.
A fast run of variable length fits into a fixed quiet subinterval. -/
namespace Arrow
open Finset Round4.PeriodicRepair PositiveParking Radius
variable {M r : ℕ} [NeZero M]

def Hit (flags : Finset (ZMod M × Flag)) (x : ZMod M) (z : ZMod r) (t e : ℕ) :=
  ∃ f : Flag, (x+t,f)∈flags ∧ ((f.2+1:ℕ):ZMod r) = (roleIndex f.1:ZMod r)+z+t+e

theorem hazards {flags : Finset (ZMod M × Flag)} (test : Light flags r)
    (big : Wave.floor≤r) (room : horizon r < M) (x : ZMod M) (z : ZMod r) :
    ∃ (S : Finset ℕ) (L : ℕ), S.card ≤ allowance ∧ 0<L ∧ L+2*delays<width r ∧
    ∀ t e : ℕ, t≤2*width r → e≤4*delays+3 → Hit flags x z t e →
      e/2 ∈ S ∧ (t<L ∨ L+2*delays≤t) := by
  have hr := Wave.giant big
  have large := Wave.size big
  have hd : 192 ≤ delays := (by decide : 192 ≤ 2^192).trans Wave.ud
  have ha : 64*allowance < delays := Wave.err
  have bound : 2*width r+4*delays+3<spanCount := by
    change 2*(32*delays^2)+4*delays+3<512*delays^2
    nlinarith
  have space : spanCount ≤ r := by change 2*(spanCount+2)≤r at large; omega
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨D,small,cover⟩ := test x z
  let S := D.image fun p =>
    (((p.2.2+1:ℕ):ZMod r) - roleIndex p.2.1 - z - p.1).val / 2
  let taken := D.image fun p => (p.1.val-1)/(2*delays)
  obtain ⟨b,mem,no⟩ := exists_mem_notMem_of_card_lt_card
    (show taken.card < (range (allowance+1)).card by
      rw [card_range]; exact (card_image_le.trans small).trans_lt (Nat.lt_succ_self _))
  let L := 1+b*(2*delays)
  have lim := mem_range.mp mem
  refine ⟨S,L,card_image_le.trans small,by unfold L; omega,?_,?_⟩
  · unfold L
    change 1+b*(2*delays)+2*delays<32*delays^2
    have hb : b≤delays := by omega
    nlinarith
  intro t e ht he hit
  obtain ⟨f,yes,eq⟩ := hit
  have time : t≤horizon r := ht.trans (by unfold width horizon; omega)
  have ti : t<r := by omega
  have ti' : e<r := by omega
  have event : ((t:ZMod r),f)∈D := by
    have good : inBand z f := by
      refine ⟨⟨t+e,by omega⟩,?_⟩
      rw [eq]; simp only [Nat.cast_add,add_assoc]
    have get := cover (x+t,f) yes
    simp only [add_sub_cancel_left,ZMod.val_natCast_of_lt (time.trans_lt room)] at get
    exact get time ((eligible_iff _ _ time).mpr good)
  constructor
  · apply mem_image.mpr
    refine ⟨_,event,?_⟩
    dsimp only
    rw [eq,show (roleIndex f.1:ZMod r)+z+t+e-roleIndex f.1-z-t=e by abel,
      ZMod.val_natCast_of_lt ti']
  · by_contra! yes
    apply no
    refine mem_image.mpr ⟨_,event,?_⟩
    dsimp only
    rw [ZMod.val_natCast_of_lt ti]
    apply Nat.div_eq_of_lt_le
    · unfold L at yes; omega
    · rw [Nat.succ_mul]; unfold L at yes; omega

end Arrow
