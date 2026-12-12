import Sweep.Hash
import Sweep.Rigidity
import Radius.Mask

/-! The missing entry is recovered by the alternating sum, even when the
ordinary sum of a catalogue element is nonzero. -/
namespace Sweep
open Round4.Catalogue Finset
variable {M nOrd b d g L : Nat} [NeZero M]

def check (b d : ℕ) (q : Shape nOrd M) : Check b d :=
  encode b d fun i => (q i).val

private theorem recover_omission {q v : Shape nOrd M} (hq : GapShape g q) (hv : GapShape g v)
    (total : |∑ i, displacement q v i| ≤ (nOrd:ℤ))
    (tint : Radius.tint (nOrd+2) q = Radius.tint (nOrd+2) v)
    (miss : Fin (nOrd+1)) (zero : ∀ i, i ≠ miss → displacement q v i = 0) : q = v := by
  rw [sum_eq_single miss (fun i _ hi => zero i hi) (by simp)] at total
  have strict {w : Shape nOrd M} (h : GapShape g w) : StrictMono (fun i => (w i).val) :=
    fun i j lt => (Nat.lt_succ_self _).trans (h.separation i j lt)
  have congruence : ∑ i, (-1 : ZMod (nOrd+2))^i.val * (displacement q v i : ZMod (nOrd+2)) = 0 := by
    unfold Radius.tint at tint
    rw [Radius.ordered_alt _ (strict hq),Radius.ordered_alt _ (strict hv)] at tint
    simp only [displacement,Int.cast_sub,Int.cast_natCast,mul_sub,sum_sub_distrib,tint,sub_self]
  rw [sum_eq_single miss (fun i _ hi => by simp [zero i hi]) (by simp)] at congruence
  have z : (displacement q v miss : ZMod (nOrd+2)) = 0 := by
    rcases Radius.sign_power (J := nOrd+2) miss.val with s|s <;> simpa [s] using congruence
  have m := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z) (by omega)
  funext i
  apply Fin.ext
  have e : displacement q v i=0 := by by_cases h : i=miss; exact h ▸ m; exact zero i h
  unfold displacement at e; omega

theorem within_cell_unique {q v : Shape nOrd M} (cq : CodingShape g L q) (cv : CodingShape g L v)
    (hg : 0 < g) (hL : 0 < L) (hd : 2 ≤ nOrd) (trip : nOrd=3*(nOrd/3)) (big : 4≤nOrd/3) (hb : 0<b) (hk : nOrd+1 < b^d)
    (size : (nOrd+1)*L+nOrd < M) (room : 2*L+4 ≤ M)
    (same : Close L q v) (conf : PositionalConflict q v)
    (coincide : check b d v = check b d q)
    (tint : Radius.tint (nOrd+2) q=Radius.tint (nOrd+2) v) : q = v := by
  have code : encode b d (displacement q v) = 0 := by
    have e := encode_sub b d (n := nOrd) (fun i => (v i).val) (fun i => (q i).val)
    exact e.trans (sub_eq_zero.mpr coincide)
  have align := alignment hd hg hL cq cv same
  obtain ⟨total,miss,p1,p2,c,form⟩ :=
    diagonal_form cq.gaps cv.gaps hg hL hd size room same cq.differences align conf
  apply recover_omission cq.gaps cv.gaps total tint miss
  exact residue_rigidity trip big hb hk (displacement q v)
    (by simp [displacement,cq.gaps.anchor,cv.gaps.anchor]) total code miss p1 p2 c form

end Sweep
