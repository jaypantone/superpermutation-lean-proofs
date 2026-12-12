import Round4.LabelledGate

namespace Round4.GuardSampling
open Finset Real Round4.Catalogue Round4.RendererRanks Round4.GuardPatterns
variable {M d r h h' T J G : Nat} [NeZero M] {α : Type} [DecidableEq α]

omit [NeZero M] in
/-- A fixed subarc lies before every possible position of a moving mark
in the signed window. The inclusion also covers short or wrapping arcs. -/
theorem common_arc (z : ZMod M) (L T : Nat) (δ : ℤ) (span : |δ|≤(T:ℤ)) :
    precedingArc (z-(T:ZMod M)) (L-2*T) ⊆ precedingArc (z+(δ:ZMod M)) L := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have ii := mem_range.mp hi
  have limits := abs_le.mp span
  let j := ((T:ℤ)+δ).toNat+i
  have value : (((T:ℤ)+δ).toNat:ℤ)=T+δ := Int.toNat_of_nonneg (by omega)
  refine mem_image.mpr ⟨j,mem_range.mpr (by dsimp [j]; omega),?_⟩
  have shifted := congrArg (fun v : ℤ => (v:ZMod M)) value
  dsimp [j]; push_cast at shifted ⊢; linear_combination -shifted

/-- Every actual stationary collision leaves a common empty interval at
its named mark throughout the time window. The tested ordinary names
can be chosen in advance and may exclude any further labels. -/
theorem private_empty_arc {I : Type} [Fintype I] [DecidableEq I]
    (F G : Frame α d M) (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape) (hr : 4096≤r)
    (anchor : F.bg 0=G.bg 0) (meet : F.literal.IsRotated G.literal)
    (v j : Fin (d+2)) (common : F.res j=G.res v) (y : I → Fin M)
    (e : Option (Fin (d+2)) ≃ Option I) (c : Choice I) (shared : e (some v)=none)
    (mob : e none=some c.mobile) (mark : e (some 0)=c.mark)
    (resident : ∀ l u, e (some l)=some u → F.bg (y u)=G.res l)
    (t : ZMod M) (δ : ℤ) (time : F.shift=t+δ) (span : |δ|≤(T:ℤ)) :
    let endpoint := c.mark.elim (((F.shape j).val:ZMod M)+t-T) (fun u => ((y u).val:ZMod M))
    ∀ u, u≠c.mobile → c.mark≠some u → ((y u).val:ZMod M)∉precedingArc endpoint (h-4*r-2*T) := by
  let loc (l) := (e (some l)).elim 0 y
  have atOther (l) (ne : l≠v) : F.bg (loc l)=G.res l := by
    cases eq : e (some l) with
    | none => exact False.elim (ne (Option.some.inj (e.injective (eq.trans shared.symm))))
    | some u => simpa [loc,eq] using resident l u eq
  obtain ⟨t',p,err,bound,eq⟩ := shared_stationary_ranks F G rf rg bf bg anchor meet v j common loc atOther
  let pos (l : Fin (d+2)) : ZMod M := if l=v then ((F.shape j).val:ZMod M)+F.shift else (loc l).val
  have coarse : RankComparison G.shape pos r := ⟨t',p,err,fun l => (bound l).trans (by exact_mod_cast sharp_le_coarse hr),eq⟩
  have gap := arc_of_ranks rg (by omega) coarse
  intro endpoint u notMobile notMark inside
  obtain ⟨z,role⟩ := e.surjective (some u)
  cases z with
  | none => exact notMobile (Option.some.inj (role.symm.trans mob))
  | some i =>
    have i₀ : i≠0 := by rintro rfl; exact notMark (mark.symm.trans role)
    have iv : i≠v := by rintro rfl; rw [shared] at role; contradiction
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero i₀
    apply gap l
    have index : pos l.succ=((y u).val:ZMod M) := by simp [pos,iv,loc,role]
    rw [index]
    cases m : c.mark with
    | none =>
      have v₀ := Option.some.inj (e.injective ((mark.trans m).trans shared.symm))
      change ((y u).val:ZMod M)∈precedingArc (pos 0) _
      rw [show pos 0=((F.shape j).val:ZMod M)+t+δ by simp [pos,v₀,time,add_assoc]]
      apply common_arc _ _ T δ span; simpa only [endpoint,m,Option.elim_none] using inside
    | some x =>
      have non : (0:Fin (d+2))≠v := by
        intro eq; rw [← eq,mark,m] at shared; contradiction
      have actual : pos 0=((y x).val:ZMod M) := by simp [pos,non,loc,mark,m]
      rw [actual]; simp only [endpoint,m,Option.elim_some] at inside
      obtain ⟨i,hi,eq⟩ := mem_image.mp inside
      exact mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le (Nat.sub_le ..)),eq⟩

/-- Uniform avoidance by the guards remaining after reserving a tester,
a private mark, and intersections with other affine lines. -/
noncomputable def allowanceLoss (r : ℕ) := ⌊√(r:ℝ)⌋₊

theorem lossHalf {r : ℕ} (big : 4096 ≤ r) : 2*allowanceLoss r ≤ r := by
  have rr : (4096:ℝ)≤r := by exact_mod_cast big
  have lo : (allowanceLoss r:ℝ) ≤ √(r:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have sq := Real.sq_sqrt (show 0≤(r:ℝ) by positivity)
  have v : 2*(allowanceLoss r:ℝ)≤r := by nlinarith
  exact_mod_cast v

theorem local_arc_decay (s : SampleScale r M d h J) {N A : Nat}
    (count : d≤N+allowanceLoss r+1) (avail : h≤A+(4*r+2*T+G+2))
    (overhead : (r:ℝ)*(4*r+2*T+G+2)/M≤0.25) : exp (-(N:ℝ)*A/M)≤1/(r:ℝ) := by
  have rr := s.roles; have dr := s.labels
  have mp : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have th : (h:ℝ)≤A+(4*r+2*T+G+2) := by exact_mod_cast avail
  have correction := mul_le_mul_of_nonneg_left th (show 0≤(d:ℝ) by positivity)
  have fix := mul_le_mul_of_nonneg_right (show (d:ℝ)≤r by exact_mod_cast (show d≤r by omega))
    (show 0≤4*(r:ℝ)+2*T+G+2 by positivity)
  let K := min d N
  have cap : d≤K+(allowanceLoss r+1) := by dsimp [K]; omega
  have prod := mul_le_mul_of_nonneg_right (show (d:ℝ)≤K+(allowanceLoss r+1) by exact_mod_cast cap) (show 0≤(h:ℝ) by positivity)
  have rem := mul_le_mul_of_nonneg_left th (show 0≤(K:ℝ) by positivity)
  have kn := mul_le_mul_of_nonneg_right (show (K:ℝ)≤N by exact_mod_cast min_le_right d N) (show 0≤(A:ℝ) by positivity)
  have kd := mul_le_mul_of_nonneg_right (show (K:ℝ)≤d by exact_mod_cast min_le_left d N)
    (show 0≤4*(r:ℝ)+2*T+G+2 by positivity)
  have exponent := s.exponent; rw [← mul_div_assoc,le_div_iff₀ mp] at exponent
  have budget : ((allowanceLoss r:ℝ)+1)*h ≤ 0.4*M := by
    have jp : 0<(J:ℝ) := by exact_mod_cast s.J_pos
    have jM : J≤M := s.cutoff ▸ Nat.sub_le ..
    have span : (h:ℝ)/M ≤ (h:ℝ)/J := div_le_div_of_nonneg_left (by positivity) jp (by exact_mod_cast jM)
    have w := (mul_le_mul_of_nonneg_right span (sqrt_nonneg (r:ℝ))).trans s.scaled
    rw [div_mul_eq_mul_div,div_le_iff₀ mp] at w
    have lo : (allowanceLoss r:ℝ) ≤ √(r:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have v := s.width
    rw [div_le_iff₀ mp] at v
    nlinarith
  rw [div_le_iff₀ mp] at overhead
  have cost : -(N:ℝ)*A/M≤0.65-log (3*(r:ℝ)) := by rw [div_le_iff₀ mp]; nlinarith
  have ceiling : exp (0.65:ℝ)≤3 := by
    have z := add_one_le_exp (-0.65); rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at z; linarith
  apply (exp_le_exp.mpr cost).trans
  rw [exp_sub,exp_log (by positivity)]
  apply (div_le_div_of_nonneg_right ceiling (by positivity)).trans; exact le_of_eq (by field_simp)

end Round4.GuardSampling
