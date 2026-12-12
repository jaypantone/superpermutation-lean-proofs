import Radius.Translation
import Arrow.Alternate

namespace Radius
open Finset Round4.Catalogue
variable {k J M n g : ℕ} [NeZero M]

def Near (L : ℕ) (u v : ZMod J) : Prop :=
  ∃ w : ℤ, |w| ≤ (L:ℤ) ∧ (u = v+w ∨ u = -v+w)

theorem Near.translate {L : ℕ} {u v : ZMod J} (h : Near L u v) {c : ℤ} (b : |c| ≤ 1) :
    Near (L+1) (u+(c:ZMod J)) v := by
  obtain ⟨e,t,f⟩ := h
  refine ⟨e+c,(abs_add_le ..).trans (by push_cast; omega),?_⟩
  rcases f with f|f
  · left; rw [f,Int.cast_add,add_assoc]
  · right; rw [f,Int.cast_add,add_assoc]

theorem Near.opposite {L : ℕ} {u v : ZMod J} (h : Near L u v) : Near L (-u) v := by
  obtain ⟨e,t,f⟩ := h
  refine ⟨-e,by simpa using t,?_⟩
  rcases f with f|f
  · right; rw [f,Int.cast_neg]; abel
  · left; rw [f,Int.cast_neg]; abel

theorem ordered_alt (J : ℕ) {a : Fin k → ℕ} (h : StrictMono a) :
    alt J a = ∑ i, (-1 : ZMod J)^i.val * a i := by
  simp only [alt, ord_index h]

def tint (J : ℕ) (q : Shape n M) := alt J fun i => (q i).val

theorem shape_close (J : ℕ) (ev : Even (n+1)) (div : J ∣ M) {q : Shape n M}
    (hq : GapShape g q) (hg : 0 < g) (p : Prefix n) (z : ZMod M) :
    Near 4 (around J (fullSites q p.mask z)) (tint J q) := by
  let a (i) := (q i).val
  have strict : StrictMono a := fun i j h => (Nat.lt_succ_self _).trans (hq.separation i j h)
  let b := coord q p.mask
  have mono : StrictMono b := coord_strict hq _
  have inside (i) : b i < M := coord_lt hq hg _ _
  have inj : Function.Injective (fun i => (b i:ZMod M)) := by
    intro i j h; apply mono.injective
    have t := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (inside _)] using t
  have rot : around J (fullSites q p.mask z) = alt J b ∨
      around J (fullSites q p.mask z) = -alt J b := by
    have eq : fullSites q p.mask z = univ.image (fun i => (b i:ZMod M)+z) :=
      image_congr fun i _ => site_coord hq p.mask z i
    rw [eq]
    exact around_translate J ev div b (fun i => (inside i).le) inj z
  suffices h : Near 4 (alt J b) (tint J q) from rot.elim (fun e => e ▸ h) (fun e => e ▸ h.opposite)
  refine ⟨_,Arrow.mask_bound p,Or.inl ?_⟩
  have value (i : Fin (n+1)) : (b i:ZMod J) =
      a i + (bitShift p.mask i:ZMod J) := by
    have w : (b i:ℤ) = a i + bitShift p.mask i := by
      have e := coord_spec hq p.mask i
      dsimp [b,a,bitShift]; omega
    have h := congrArg (fun x : ℤ => (x:ZMod J)) w
    simpa using h
  change alt J b = alt J a + _
  rw [ordered_alt J mono,ordered_alt J strict]
  simp [value,mul_add,sum_add_distrib]

end Radius
