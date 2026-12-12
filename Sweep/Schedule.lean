import Sweep.Step
import Sweep.Boundary

variable [Wave.Plan]

namespace Sweep
set_option exponentiation.threshold 20000
open CoefficientTwoPrecision StageState

/-- Iterate actual padded stages within one epoch. Each source alphabet is
the output of the preceding extension, with one common bound on the price. -/
theorem epoch {gain s m b n r : Nat} (S : BuiltStage m)
    (pars : Parameters r (2^s) gain) (odd : Odd r) (period : Radius.period∣r) (res : r%3=2)
    (hs : 1240000≤s) (size : Growth r n) (remain : n≤2*b) (base : b≤m)
    (room : m+used n (accuracy s) (2^s) r≤n) :
    ∃ T : BuiltStage (m+used n (accuracy s) (2^s) r), (T.p:ℝ)≤(S.p:ℝ)/(4096*(accuracy s:ℝ)) ∧
      0≤(S.p:ℝ)-T.p ∧
      (b:ℝ)*((T.X:ℝ)-S.X)≤(2+2.1/(r:ℝ))*((S.p:ℝ)-T.p) ∧
      (b:ℝ)*((T.zmass:ℝ)-S.zmass)≤r*((T.X:ℝ)-S.X) := by
  let N := steps n (accuracy s) r
  let w := r*(2^s+r)
  let e := Real.exp (-((gain:ℝ)*((2^s:Nat):ℝ)^2)/(2^1180*(n:ℝ)))
  have en : 0≤e := (Real.exp_pos _).le
  have iter (i : Nat) (hi : i≤N) : ∃ T : BuiltStage (m+i*w),
      (T.p:ℝ)≤(S.p:ℝ)*e^i ∧ 0≤(S.p:ℝ)-T.p ∧
      (b:ℝ)*((T.X:ℝ)-S.X)≤(2+2.1/(r:ℝ))*((S.p:ℝ)-T.p) ∧
      (b:ℝ)*((T.zmass:ℝ)-S.zmass)≤r*((T.X:ℝ)-S.X) := by
    induction i with
    | zero => exact ⟨S.reindex (by simp),by simp,by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨U,bound,drop,cost,circ⟩ := ih (by omega)
      have fit : m+i*w+w≤n := (Nat.add_le_add_left (Nat.mul_le_mul_right w hi) m) |>.trans room |> fun h => by simpa only [Nat.succ_mul,Nat.add_assoc] using h
      obtain ⟨V,con,delta,_,price,c⟩ := extend U pars odd period res size remain (by omega) fit
      have next : m+i*w+w=m+(i+1)*w := by ring
      refine ⟨V.reindex next,?_⟩
      simp only [BuiltStage.reindex_p,BuiltStage.reindex_X,BuiltStage.reindex_zmass]
      refine ⟨con.trans ((mul_le_mul_of_nonneg_right bound en).trans_eq (by rw [pow_succ,mul_assoc])),by linarith,?_,?_⟩
      · nlinarith only [cost,price]
      · nlinarith only [circ,c]
  obtain ⟨T,bound,drop,cost,circ⟩ := iter N le_rfl
  have endExp : e^N≤1/(4096*(accuracy s:ℝ)) := by
    dsimp only [e]; rw [← Real.exp_nat_mul]
    convert exposure pars hs size using 2; ring
  have pp : 0≤(S.p:ℝ) := by exact_mod_cast S.p_nonneg
  exact ⟨T,bound.trans ((mul_le_mul_of_nonneg_left endExp pp).trans_eq (by ring)),drop,cost,circ⟩


/-- All extensions use the same field. The accuracy parameter controls
how many letters are spent on the extensions and on the dense tail. -/
theorem schedule {s r n A : ℕ} (pars : Parameters r (2^s) A)
    (hs : 1240000≤s) (odd : Odd r) (period : Radius.period∣r) (res : r%3=2) (size : Growth r n) :
    let R := accuracy s
    ∃ m, ∃ S : BuiltStage m, m≤tailStart n ∧ n≤2*m ∧ 49≤m ∧
      (n:ℝ)*(S.X:ℝ)≤(2+3.15/R)/(1-0.51/(R:ℝ)) ∧
      (n:ℝ)*(S.zmass:ℝ)≤6*r/n ∧ (S.p:ℝ)≤1/(4096*(R:ℝ)) := by
  intro R
  let b := origin n R
  have Rbig : 18377≤R := (accuracy_bounds hs).1
  have Rpos : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have fit : R ≤ r := (accuracy_bounds hs).2.trans pars.narrow
  obtain ⟨half,old⟩ := start_range Rbig fit size
  change n≤2*b at half
  change 49≤b at old
  have stop : b+used n R (2^s) r≤tailStart n := reserve Rbig fit pars.narrow size
  obtain ⟨V,p0,x0,z0⟩ := initial b (by omega)
  obtain ⟨S,p,drop,cost,z⟩ := epoch V pars odd period res hs size half le_rfl (stop.trans (Nat.sub_le n (tailLength n)))
  simp only [p0,x0,z0,Rat.cast_zero,Rat.cast_one,sub_zero] at p cost z
  have nn : 0<(n:ℝ) := by have h : b≤n := Nat.sub_le ..; exact_mod_cast (show 0<n by omega)
  have pp : 0≤(S.p:ℝ) := by exact_mod_cast S.p_nonneg
  have xp : 0≤(S.X:ℝ) := by exact_mod_cast S.X_nonneg
  have zp : 0≤(S.zmass:ℝ) := by exact_mod_cast S.zmass_nonneg
  have cmax : (b:ℝ)*(S.X:ℝ)≤2+3.15/R := by
    apply cost.trans
    have haveFit : (R:ℝ)≤r := by exact_mod_cast fit
    have bound : 2.1/(r:ℝ)≤3.15/R := by gcongr; norm_num
    exact (mul_le_of_le_one_right (by positivity) (show 1-(S.p:ℝ)≤1 by linarith)).trans
      (add_le_add_right bound _)
  have source : (n:ℝ)*(1-0.51/(R:ℝ))≤b := by
    have t := Nat.div_mul_le_self (51*n) (100*R)
    have realt := Nat.cast_le (α:=ℝ) |>.mpr t
    push_cast at realt
    let q := 51*n/(100*R)
    have qn : q≤n := Nat.div_le_of_le_mul (by nlinarith only [Nat.mul_le_mul_left n Rbig])
    change _ ≤ ((n-q:ℕ):ℝ)
    rw [Nat.cast_sub qn]
    apply (mul_le_mul_iff_left₀ Rpos).mp
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ Rpos.ne']
    dsimp [q]; linarith only [realt]
  have R2 : (2:ℝ)≤R := by exact_mod_cast (show 2≤R by omega)
  have den : 0<1-0.51/(R:ℝ) := sub_pos.mpr ((div_lt_one Rpos).mpr (by linarith))
  have price : (n:ℝ)*(S.X:ℝ)≤(2+3.15/R)/(1-0.51/(R:ℝ)) := by
    rw [le_div_iff₀ den]; nlinarith only [cmax,mul_le_mul_of_nonneg_right source xp]
  have three : (n:ℝ)*(S.X:ℝ)≤3 := price.trans (by
    rw [div_le_iff₀ den]; field_simp [Rpos.ne']; have v : (18377:ℝ)≤R := by exact_mod_cast Rbig
    linarith)
  have he : (n:ℝ)≤2*b := by exact_mod_cast half
  have endC : (n:ℝ)*(S.zmass:ℝ)≤6*r/n := by
    rw [le_div_iff₀ nn]
    have h : (n:ℝ)*(S.zmass:ℝ)≤2*r*S.X := by nlinarith only [mul_le_mul_of_nonneg_right he zp,z]
    nlinarith only [mul_le_mul_of_nonneg_right h nn.le,mul_le_mul_of_nonneg_left three (show 0≤(r:ℝ) by positivity)]
  have after : b≤b+used n R (2^s) r := Nat.le_add_right ..
  exact ⟨_,S,stop,half.trans (Nat.mul_le_mul_left _ after),old.trans after,price,endC,p⟩

end Sweep
