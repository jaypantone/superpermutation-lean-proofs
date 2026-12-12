import Sweep.Grid

namespace Sweep.Grid
open Finset
variable {b d i j k : ℕ}

def period (b d : ℕ) := 4*(d+1)*b^2
abbrev Image (b d : ℕ) := (Fin d → ZMod (2*b)) × ZMod (period b d)
abbrev Code (b d : ℕ) := ZMod (period b d) × Image b d

def lift (b d i : ℕ) : Image b d :=
  (fun u => ((point b d i u : ℤ) : ZMod (2*b)), (sq (point b d i) : ZMod (period b d)))

theorem cast_inj {q : ℕ} {x y : ℤ} (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
    (h : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have dv : (q : ℤ) ∣ x-y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,h,sub_self])
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega)
  omega

theorem coords (hb : 0<b) (hi : i < b^d) (hj : j < b^d) (e : lift b d i = lift b d j) :
    i = j := by
  apply point_inj hb hi hj
  funext u
  have pi := bounds hb i u
  have pj := bounds hb j u
  exact cast_inj (q := 2*b) (by omega) (by omega) (congrFun (congrArg Prod.fst e) u)

theorem lifted_pair (hb : 0<b) (hi : i < b^d) (hj : j < b^d) (hk : k+1 < b^d)
    (e : lift b d i + lift b d j = lift b d (k+1) + lift b d k) :
    i = k+1 ∧ j = k ∨ i = k ∧ j = k+1 := by
  have co : point b d i + point b d j = point b d (k+1) + point b d k := by
    funext u
    simp only [Pi.add_apply]
    have p₁ := bounds hb i u
    have p₂ := bounds hb j u
    have p₃ := bounds hb (k+1) u
    have p₄ := bounds hb k u
    apply cast_inj (q:=2*b) (by omega) (by omega)
    rw [Int.cast_add,Int.cast_add]
    exact congrFun (congrArg Prod.fst e) u
  have en : sq (point b d i) + sq (point b d j) =
      sq (point b d (k+1)) + sq (point b d k) := by
    have p₁ := square_bounds (d:=d) hb i
    have p₂ := square_bounds (d:=d) hb j
    have p₃ := square_bounds (d:=d) hb (k+1)
    have p₄ := square_bounds (d:=d) hb k
    have gt : 2*(d:ℤ)*b^2 < (period b d : ℤ) := by
      unfold period
      push_cast
      have h : 0 < (b:ℤ)^2 := by positivity
      nlinarith [show 0 ≤ (d:ℤ)*b^2 by positivity]
    apply cast_inj (q:=period b d)
      (by constructor <;> linarith) (by constructor <;> linarith)
    rw [Int.cast_add,Int.cast_add]
    exact congrArg Prod.snd e
  have kc : k < b^d := by omega
  rcases equal_step _ _ _ _ co en (step hb k hk) with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl ⟨point_inj hb hi hk l,point_inj hb hj kc r⟩
  · exact Or.inr ⟨point_inj hb hi kc l,point_inj hb hj hk r⟩

theorem killed (z : Image b d) : (period b d : ℤ) • z = 0 := by
  have dv : (2*b:ℕ) ∣ period b d := ⟨2*(d+1)*b,by unfold period; ring⟩
  have zz : (period b d : ZMod (2*b)) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
  ext u
  · simp [zsmul_eq_mul,zz]
  · simp [zsmul_eq_mul]

theorem same_multiple (x y : ℤ) (h : (x : ZMod (period b d)) = (y : ZMod (period b d)))
    (z : Image b d) : x • z = y • z := by
  have dv : (period b d : ℤ) ∣ x-y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,h,sub_self])
  obtain ⟨w,hw⟩ := dv
  apply sub_eq_zero.mp
  rw [← sub_smul,hw,mul_comm _ w,mul_smul,killed,smul_zero]

def pos (i : ℕ) : ℤ := if i%2=1 then 1 else 0
def trace (b d i : ℕ) : Code b d :=
  ((pos i : ZMod (period b d)),if i%2=1 then lift b d i else -(lift b d i))

theorem recover (hb : 0<b) (hi : i < b^d) (hj : j < b^d) (hk : k+1 < b^d)
    (w : ℤ) (e : trace b d j - trace b d i = w • (trace b d (k+1) - trace b d k)) :
    i = j ∨ i = k+1 ∧ j = k ∨ i = k ∧ j = k+1 := by
  have balance : ((pos j - pos i : ℤ) : ZMod (period b d)) =
      ((w*(pos (k+1) - pos k) : ℤ) : ZMod (period b d)) := by
    simpa [trace, zsmul_eq_mul] using congrArg Prod.fst e
  let z := lift b d (k+1) + lift b d k
  have step_eq : (trace b d (k+1) - trace b d k).2 = (pos (k+1) - pos k) • z := by
    by_cases h : k%2=1
    · have u : (k+1)%2 ≠ 1 := by omega
      simp [trace,pos,h,u,z,sub_eq_add_neg]
    · have u : (k+1)%2 = 1 := by omega
      simp [trace,pos,h,u,z]
  have key : (trace b d j).2 - (trace b d i).2 = (pos j - pos i) • z := by
    rw [same_multiple _ _ balance z,mul_smul,← step_eq]
    exact congrArg Prod.snd e
  by_cases a : i%2=1 <;> by_cases v : j%2=1
  · left
    exact coords hb hi hj (by simpa [trace,pos,a,v,sub_eq_zero] using (sub_eq_zero.mp
      (show lift b d j - lift b d i = 0 by simpa [trace,pos,a,v] using key)).symm)
  · right; apply lifted_pair hb hi hj hk
    have : -(lift b d j) - lift b d i = -z := by simpa [trace,pos,a,v] using key
    change _ = z
    abel_nf at this ⊢
    exact neg_injective (by simpa [add_comm,sub_eq_add_neg] using this)
  · right; apply lifted_pair hb hi hj hk
    simpa [trace,pos,a,v,add_comm,z] using key
  · left
    exact coords hb hi hj (sub_eq_zero.mp (by simpa [trace,pos,a,v,sub_eq_add_neg,add_comm] using key))
end Sweep.Grid
