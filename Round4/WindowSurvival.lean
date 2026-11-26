import Round4.TruncationMass

namespace Round4.Catalogue
open Real

/-- Parameters for counting losses after truncation. These are all
consequences of the paper's ceiling, label count and stage size. -/
structure SampleScale (r M d h J : Nat) : Prop where
  labels : d+3=r
  cutoff : J=M-h
  h_le_J : h ≤ J
  J_pos : 0<J
  width : (h:ℝ)/M ≤ 0.003
  dependent : (h:ℝ)/J < 0.003
  scaled : ((h:ℝ)/J)*√(r:ℝ) ≤ 0.152
  exponent : log (3*(r:ℝ)) ≤ d*((h:ℝ)/M)
  stage : (100000000:ℝ)*(r:ℝ)^2 ≤ M
  roles : 4096 ≤ r

theorem sample_scale (r M : Nat) (hr : 4096≤r) (stage : 100000000*r^2 ≤ M) :
    let d := r-3
    let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
    SampleScale r M d h (M-h) := by
  let d := r-3
  let h := ⌈(M:ℝ)*log (3*(r:ℝ))/d⌉₊
  let x := (h:ℝ)/M
  have rr : (4096:ℝ) ≤ r := by exact_mod_cast hr
  have size : (100000000:ℝ)*(r:ℝ)^2 ≤ M := by exact_mod_cast stage
  have mp : 0<(M:ℝ) := by nlinarith [sq_nonneg (r:ℝ)]
  have weak : 10000*r≤M := by exact_mod_cast (show 10000*(r:ℝ) ≤ M by nlinarith [sq_nonneg ((r:ℝ)-1)])
  obtain ⟨low,_,width,scaled,_⟩ := truncation_width r M hr weak
  change x≤0.003 at width
  change x*√(r:ℝ) ≤ 0.151 at scaled
  have xp : 0≤x := by dsimp [x]; positivity
  have hm : h≤M := by
    exact_mod_cast (div_le_one mp).mp (show x≤1 by linarith)
  have hmul : x*(M:ℝ)=h := div_mul_cancel₀ _ mp.ne'
  have jreal : ((M-h:Nat):ℝ)=(1-x)*M := by rw [Nat.cast_sub hm]; linarith
  have jp : 0<((M-h:Nat):ℝ) := by rw [jreal]; exact mul_pos (by linarith) mp
  have root := sq_sqrt (show 0≤(r:ℝ) by positivity)
  have big : 64≤√(r:ℝ) := by nlinarith [sqrt_nonneg (r:ℝ)]
  have sharp : x ≤ 0.00236 := by nlinarith [mul_le_mul_of_nonneg_left big xp]
  have transfer : (h:ℝ)/(M-h:Nat) = x/(1-x) := by rw [jreal,← hmul]; field_simp
  change SampleScale r M d h (M-h)
  refine ⟨by dsimp [d]; omega,rfl,?_,by exact_mod_cast jp,width,?_,?_,low,size,hr⟩
  · exact_mod_cast (show (h:ℝ) ≤ ((M-h:Nat):ℝ) by
      rw [jreal,← hmul]; exact mul_le_mul_of_nonneg_right (by linarith) mp.le)
  · rw [transfer,div_lt_iff₀ (by linarith : 0<1-x)]; linarith
  · rw [transfer,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<1-x)]; linarith

private theorem avoid_pow {J u e : Nat} (jp : 0<J) (within : u≤J) :
    (((J-u:Nat):ℝ)/J)^e ≤ exp (-(e:ℝ)*((u:ℝ)/J)) := by
  have jp' : 0<(J:ℝ) := by exact_mod_cast jp
  have ratio : ((J-u:Nat):ℝ)/J=1-(u:ℝ)/J := by rw [Nat.cast_sub within]; field_simp
  have bound : ((J-u:Nat):ℝ)/J ≤ exp (-((u:ℝ)/J)) := by
    rw [ratio]; linarith [add_one_le_exp (-((u:ℝ)/J))]
  simpa [← exp_nat_mul] using pow_le_pow_left₀ (by positivity) bound e

/-- The remaining independent coordinates miss a specific interval of h−t
sites. The correction records both the removed labels and the shortened interval. -/
theorem truncated_window_avoidance {r M d h J a t : Nat} (scale : SampleScale r M d h J)
    (few : a ≤ d) :
    (((J-(h-t):Nat):ℝ)/J)^(d-a) ≤
      exp ((a:ℝ)*0.003+(r:ℝ)*t/M)/(3*(r:ℝ)) := by
  have dd := scale.labels
  have jr := scale.J_pos
  have jM : J≤M := scale.cutoff ▸ Nat.sub_le ..
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have jp : 0<(J:ℝ) := by exact_mod_cast jr
  have rp : 0<3*(r:ℝ) := by exact_mod_cast (show 0<3*r by omega)
  have sub : (h:ℝ)-(t:ℝ) ≤ ((h-t:Nat):ℝ) := by
    by_cases ht : t≤h
    · rw [Nat.cast_sub ht]
    · rw [Nat.sub_eq_zero_of_le (by omega : h≤t)]; simp; exact_mod_cast (by omega : h≤t)
  have small := mul_le_mul_of_nonneg_left scale.width (show 0≤(a:ℝ) by positivity)
  have correction : (d:ℝ)*t ≤ (r:ℝ)*t := by
    gcongr
    exact_mod_cast (by omega : d≤r)
  let u := h-t
  have prod : ((d-a:Nat):ℝ)*(u:ℝ)/(M:ℝ) ≥
      (d:ℝ)*((h:ℝ)/M) - (a:ℝ)*0.003-(r:ℝ)*t/M := by
    rw [ge_iff_le,le_div_iff₀ mp]
    have dx : (d:ℝ)*((h:ℝ)/M)*M = d*h := by field_simp
    have rx : (r:ℝ)*t/M*M = r*t := by field_simp
    have ax : (a:ℝ)*(h:ℝ) ≤ a*0.003*M := by
      simpa only [← mul_div_assoc,div_le_iff₀ mp] using small
    rw [Nat.cast_sub few]
    have bound := mul_le_mul_of_nonneg_left sub (show 0≤(d:ℝ)-a by exact sub_nonneg.mpr (by exact_mod_cast few))
    dsimp [u]; nlinarith [mul_nonneg (show 0≤(a:ℝ) by positivity) (show 0≤(t:ℝ) by positivity)]
  have compare : ((d-a:Nat):ℝ)*(u:ℝ)/M ≤ ((d-a:Nat):ℝ)*((u:ℝ)/J) := by
    rw [← mul_div_assoc]; apply div_le_div_of_nonneg_left (by positivity) jp; exact_mod_cast jM
  have bound := scale.exponent
  have base := avoid_pow (e := d-a) jr ((Nat.sub_le h t).trans scale.h_le_J)
  apply base.trans
  rw [← exp_log rp,← exp_sub]
  apply exp_le_exp.mpr
  dsimp [u] at compare prod
  linarith

/-- A convenient uniform small correction for the two local avoidance estimates. -/
theorem window_numeric {r M d h J : Nat} (s : SampleScale r M d h J) :
    (((J-h:Nat):ℝ)/J)^d ≤ 1/(3*(r:ℝ)) ∧
    (((J-(h-30*r):Nat):ℝ)/J)^(d-1) ≤ 1.005/(3*(r:ℝ)) ∧
    (((J-(h-6):Nat):ℝ)/J)^(d-2) ≤ 1.01/(3*(r:ℝ)) := by
  have dd := s.labels; have rr := s.roles
  have mp : 0<(M:ℝ) := by have := s.J_pos; have := s.cutoff; exact_mod_cast (show 0<M by omega)
  have rp : 0<(3*(r:ℝ)) := by positivity
  have rpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have room := s.stage
  have bound (t : Nat) (ht : t≤30*r) : (r:ℝ)*t/M ≤ 0.000001 := by
    rw [div_le_iff₀ mp]; have l : (t:ℝ) ≤ 30*r := by exact_mod_cast ht
    nlinarith [mul_le_mul_of_nonneg_left l rpos.le]
  have expCap (x y : ℝ) (hxy : 1 ≤ y*(1-x)) (hy : 0≤y) : exp x ≤ y := by
    have h := add_one_le_exp (-x)
    rw [exp_neg] at h
    have e := mul_le_mul_of_nonneg_left h hy
    have q : 1 ≤ y / exp x := by rw [div_eq_mul_inv]; linarith
    simpa using (le_div_iff₀ (exp_pos x)).mp q
  refine ⟨by simpa using truncated_window_avoidance (a := 0) (t := 0) s (Nat.zero_le _),?_,?_⟩
  · have b := truncated_window_avoidance (a := 1) (t := 30*r) s (by omega)
    apply b.trans; apply div_le_div_of_nonneg_right _ rp.le
    apply (exp_le_exp.mpr (show ((1:Nat):ℝ)*0.003+(r:ℝ)*(30*r:Nat)/M ≤ 0.004 by
      have := bound (30*r) le_rfl; linarith)).trans
    exact expCap _ _ (by norm_num) (by norm_num)
  · have b := truncated_window_avoidance (a := 2) (t := 6) s (by omega)
    apply b.trans; apply div_le_div_of_nonneg_right _ rp.le
    apply (exp_le_exp.mpr (show ((2:Nat):ℝ)*0.003+(r:ℝ)*(6:Nat)/M ≤ 0.007 by
      have := bound 6 (by omega); norm_num at *; linarith)).trans
    exact expCap _ _ (by norm_num) (by norm_num)

end Round4.Catalogue
