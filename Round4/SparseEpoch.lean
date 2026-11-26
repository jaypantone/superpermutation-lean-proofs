import Round4.PaddedStep
import Round4.EpochBudget

namespace Round4.Rate
open CoefficientTwoPrecision StageState

/-- Iterate actual padded stages within one epoch. Each source alphabet is
the output of the preceding extension, with one common bound on the price. -/
theorem sparse_epoch {s m b n R r : Nat} (S : BuiltStage m) (field : s≠0)
    (lower : 6*2^20*R^2≤2^s) (upper : 2^s≤12*2^20*R^2)
    (hr : 4096≤r) (rR : r≤R) (Rmin : 18377≤R) (odd : Odd r) (period : 391∣r)
    (size : scale^2*R^13≤n^2) (remain : n*(R-1)≤b*R) (base : b≤m)
    (room : m+used n R (2^s) r≤n) :
    ∃ T : BuiltStage (m+used n R (2^s) r), (T.p:ℝ)≤(S.p:ℝ)/4 ∧
      0≤(S.p:ℝ)-T.p ∧
      (b:ℝ)*((T.X:ℝ)-S.X)≤(2+2.1/(r:ℝ))*((S.p:ℝ)-T.p) ∧
      (b:ℝ)*((T.zmass:ℝ)-S.zmass)≤R*((T.X:ℝ)-S.X) := by
  let N := steps n R (2^s) r
  let w := r*(2^s+r)
  let e := Real.exp (-((2^s:Nat):ℝ)^2/(2^20*(n:ℝ)))
  have en : 0≤e := (Real.exp_pos _).le
  have iter (i : Nat) (hi : i≤N) : ∃ T : BuiltStage (m+i*w),
      (T.p:ℝ)≤(S.p:ℝ)*e^i ∧ 0≤(S.p:ℝ)-T.p ∧
      (b:ℝ)*((T.X:ℝ)-S.X)≤(2+2.1/(r:ℝ))*((S.p:ℝ)-T.p) ∧
      (b:ℝ)*((T.zmass:ℝ)-S.zmass)≤R*((T.X:ℝ)-S.X) := by
    induction i with
    | zero => exact ⟨S.reindex (by simp),by simp,by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨U,bound,drop,cost,circ⟩ := ih (by omega)
      have fit : m+i*w+w≤n := (Nat.add_le_add_left (Nat.mul_le_mul_right w hi) m) |>.trans room |> fun h => by simpa only [Nat.succ_mul,Nat.add_assoc] using h
      obtain ⟨V,con,delta,_,price,c⟩ := padded_step U field lower upper hr rR Rmin odd period size remain (by omega) fit
      have next : m+i*w+w=m+(i+1)*w := by ring
      refine ⟨V.reindex next,?_⟩
      simp only [BuiltStage.reindex_p,BuiltStage.reindex_X,BuiltStage.reindex_zmass]
      refine ⟨con.trans ((mul_le_mul_of_nonneg_right bound en).trans_eq (by rw [pow_succ,mul_assoc])),by linarith,?_,?_⟩
      · nlinarith only [cost,price]
      · nlinarith only [circ,c]
  obtain ⟨T,bound,drop,cost,circ⟩ := iter N le_rfl
  have endExp : e^N≤1/4 := by
    dsimp only [e]; rw [← Real.exp_nat_mul]
    convert epoch_exposure Rmin rR size lower upper using 2 <;> ring
  have pp : 0≤(S.p:ℝ) := by exact_mod_cast S.p_nonneg
  exact ⟨T,bound.trans ((mul_le_mul_of_nonneg_left endExp pp).trans_eq (by ring)),drop,cost,circ⟩

/-- Summation by parts for the dyadic prices with an explicit remainder.
The left endpoint at epoch zero is exactly zero. -/
private theorem price_step {p q X Y b c θ w : ℝ} (cc : 0≤c)
    (before : b*X≤2*(1-p)+c*(3/2-θ/2-w*p))
    (step : b*(Y-X)≤(2+c*w)*(p-q)) (small : w*q≤θ/4) :
    b*Y≤2*(1-q)+c*(3/2-(θ/2)/2-(w*2)*q) := by
  nlinarith only [before,step,mul_le_mul_of_nonneg_left small cc]

/-- Reach the end of all sparse epochs with bounded charge, safe-circle
mass and pending mass. The alphabet size is fixed by the width schedule. -/
theorem sparse_schedule (a n : Nat) (large : 18377≤391*(2*a+1)) (size : scale^2*(391*(2*a+1))^13≤n^2) :
    let R := 391*(2*a+1)
    ∃ m, ∃ S : BuiltStage m, m≤tailStart n ∧ n≤2*m ∧ 49≤m ∧
      (n:ℝ)*(S.X:ℝ)≤(2+3.15/R)/(1-1/(R:ℝ)) ∧
      (n:ℝ)*(S.zmass:ℝ)≤6*R/n ∧ (S.p:ℝ)≤1/(256*(R:ℝ)) := by
  intro R
  let v := 2*a+1
  let b := start n R
  have Rbig : 18377≤R := large
  have Rpos : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have R2 : (2:ℝ)≤R := by exact_mod_cast (show 2≤R by omega)
  obtain ⟨remain,half,old⟩ := initial_range Rbig size
  obtain ⟨s,field,lower,upper⟩ := field_width Rbig
  let D := 2^s
  let m (j : Nat) := boundary n R D v j
  let J := epochs R
  let c := 2.1/(R:ℝ)
  have cc : 0≤c := by dsimp [c]; positivity
  have after j : b≤m j := Nat.le_add_right ..
  have fit (j : Nat) (hj : j≤J) : m j≤tailStart n := reserve large size j hj
  have state (j : Nat) (hj : j≤J) : ∃ S : BuiltStage (m j),
      (S.p:ℝ)≤(1/4:ℝ)^j ∧
      (b:ℝ)*(S.X:ℝ)≤2*(1-(S.p:ℝ))+c*(3/2-(1/2:ℝ)^j/2-(2:ℝ)^j*(S.p:ℝ)) ∧
      (b:ℝ)*(S.zmass:ℝ)≤R*(S.X:ℝ) := by
    induction j with
    | zero =>
      have id : b=m 0 := by simp [b,m,boundary]
      obtain ⟨S,p,x,z⟩ := initial b (by omega)
      refine ⟨S.reindex id,?_⟩; simp only [BuiltStage.reindex_p,BuiltStage.reindex_X,BuiltStage.reindex_zmass,p,x,z]; norm_num
    | succ j ih =>
      obtain ⟨S,p,price,circ⟩ := ih (by omega)
      let r := lane v j
      obtain ⟨hr,rR,odd,period,dyadic⟩ := lane_properties a j (by omega)
      have end_ : m (j+1)=m j+used n R D r := boundary_succ ..
      have room := (fit _ hj).trans (Nat.sub_le n (tailLength n))
      rw [end_] at room
      obtain ⟨T,contract,drop,cost,circle⟩ := sparse_epoch S field lower upper hr rR Rbig odd period size remain (after j) room
      have p' : (T.p:ℝ)≤(1/4:ℝ)^(j+1) := by rw [pow_succ]; exact contract.trans (by linarith only [p])
      change 4096≤r at hr
      change R≤2^j*r at dyadic
      have slope : 2.1/(r:ℝ)≤c*(2:ℝ)^j := by
        dsimp [c]; rw [div_mul_eq_mul_div,div_le_div_iff₀ (by exact_mod_cast (show 0<r by omega)) Rpos]
        have h : (R:ℝ)≤(2:ℝ)^j*r := by exact_mod_cast dyadic
        linarith only [h]
      have bill := cost.trans (mul_le_mul_of_nonneg_right (add_le_add_right slope 2) drop)
      have small : (2:ℝ)^j*(T.p:ℝ)≤(1/2:ℝ)^j/4 := by
        have h := mul_le_mul_of_nonneg_left p' (show 0≤(2:ℝ)^j by positivity)
        rw [pow_succ,← mul_assoc,← mul_pow] at h
        norm_num at h ⊢; linarith only [h]
      refine ⟨T.reindex end_.symm,?_⟩; simp only [BuiltStage.reindex_p,BuiltStage.reindex_X,BuiltStage.reindex_zmass]
      refine ⟨p',?_,by nlinarith only [circ,circle]⟩
      simpa only [pow_succ,div_eq_mul_inv,one_mul] using price_step cc price bill small
  obtain ⟨S,p,cost,z⟩ := state J le_rfl
  have nn : 0<(n:ℝ) := by have h : b≤n := Nat.sub_le ..; change 49≤b at old; exact_mod_cast (show 0<n by omega)
  have pp : 0≤(S.p:ℝ) := by exact_mod_cast S.p_nonneg
  have xp : 0≤(S.X:ℝ) := by exact_mod_cast S.X_nonneg
  have zp : 0≤(S.zmass:ℝ) := by exact_mod_cast S.zmass_nonneg
  have cmax : (b:ℝ)*(S.X:ℝ)≤2+3.15/R := by
    have h1 : 0≤c*((1/2:ℝ)^J/2) := by positivity
    have h2 : 0≤c*(2:ℝ)^J*(S.p:ℝ) := by positivity
    have exactC : c*(3/2)=3.15/(R:ℝ) := by dsimp [c]; ring
    nlinarith only [cost,h1,h2,pp,exactC]
  have origin : (n:ℝ)*(1-1/(R:ℝ))≤b := by
    have h := (Nat.cast_le (α := ℝ)).mpr remain
    change n*(R-1)≤b*R at remain
    push_cast [Nat.cast_sub (show 1≤R by omega)] at h
    apply (mul_le_mul_iff_left₀ Rpos).mp
    dsimp only [b] at *; field_simp [Rpos.ne'] at * <;> nlinarith only [h]
  have den : 0<1-1/(R:ℝ) := sub_pos.mpr ((div_lt_one Rpos).mpr (by linarith))
  have price : (n:ℝ)*(S.X:ℝ)≤(2+3.15/R)/(1-1/(R:ℝ)) := by
    rw [le_div_iff₀ den]; nlinarith only [cmax,mul_le_mul_of_nonneg_right origin xp]
  have three : (n:ℝ)*(S.X:ℝ)≤3 := price.trans (by
    rw [div_le_iff₀ den]; field_simp [Rpos.ne']; have v : (18377:ℝ)≤R := by exact_mod_cast Rbig
    linarith)
  have he : (n:ℝ)≤2*b := by exact_mod_cast half
  have endC : (n:ℝ)*(S.zmass:ℝ)≤6*R/n := by
    rw [le_div_iff₀ nn]
    have h : (n:ℝ)*(S.zmass:ℝ)≤2*R*S.X := by nlinarith only [mul_le_mul_of_nonneg_right he zp,z]
    nlinarith only [mul_le_mul_of_nonneg_right h nn.le,mul_le_mul_of_nonneg_left three Rpos.le]
  have pend : (S.p:ℝ)≤1/(256*(R:ℝ)) := by
    have pow : 256*R≤4^J := by
      change 256*R≤4^(Nat.clog 4 R+4)
      rw [pow_add,Nat.mul_comm 256 R]; exact Nat.mul_le_mul_right 256 (Nat.le_pow_clog (by decide : 1<4) R)
    rw [div_pow,one_pow] at p
    exact p.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast pow))
  exact ⟨m J,S,fit _ le_rfl,half.trans (Nat.mul_le_mul_left _ (after J)),old.trans (after J),price,endC,pend⟩

end Round4.Rate
