import Round4.MeetingWindows

namespace Round4.GuardPatterns
open Finset Real Round4.Catalogue
variable {n M d r h B T : Nat} [NeZero M]

omit [NeZero M] in
/-- The signed difference of two tested residues lifts to a single
integer of size at most the sum of their radii. -/
theorem box_difference {s t : ZMod M} {U V : Nat} (u : s∈signedBox M U) (v : t∈signedBox M V) :
    ∃ e : ℤ, |e|≤(U:ℤ)+V ∧ s-t=e := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp u
  obtain ⟨b,hb,rfl⟩ := mem_image.mp v
  exact ⟨a-b,(abs_sub ..).trans (add_le_add (abs_le.mpr (mem_Icc.mp ha)) (abs_le.mpr (mem_Icc.mp hb))),by simp⟩

/-- The same fixed private mobile/mark cannot hit two different slots
of the current shape during one forward time window. -/
theorem single_slot {q : Shape (d+1) M} (raw : RawGeometry r h q) (i j : Fin (d+2))
    (a : ℤ) (scalar : a=1 ∨ a=1-((d+2:Nat):ℤ)) (size : (a.natAbs:ℤ)≤r)
    (t s y : ZMod M) (δ : ℤ) (times : t-s=δ) (span : |δ|≤(T:ℤ))
    (first : (a:ZMod M)*(t+((q i).val:ZMod M))+y ∈ signedBox M B)
    (last : (a:ZMod M)*(s+((q j).val:ZMod M))+y ∈ signedBox M B)
    (narrow : 2*(B:ℤ)+r*T≤2^68*(radial r:ℤ)) : i=j := by
  by_contra ne
  obtain ⟨b,small,diff⟩ := box_difference first last
  have types : (a:ZMod M)=1 ∨ (a:ZMod M) = -((d+1:Nat):ZMod M) := by
    rcases scalar with rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by push_cast; ring)
  have bound : |b-a*δ|≤2^68*(radial r:ℤ) := by
    rw [Int.natCast_natAbs] at size
    have prod := mul_le_mul size span (abs_nonneg _) (by positivity : (0:ℤ)≤r)
    apply (abs_sub ..).trans; rw [abs_mul]; linarith
  apply raw.scaled i j ne a types (b-a*δ) bound
  push_cast; linear_combination diff - (a:ZMod M)*times

theorem window_scales (hr : 4096≤r) :
    let B := 112*r*⌈√(r:ℝ)⌉₊
    6500*r≤B ∧ 2*B+r*(6500*r)≤1024*r^3 ∧
      2*(16*(r:ℝ)^3*B)^5 ≤ 2^56*(r:ℝ)^22*√(r:ℝ) := by
  intro B
  have rr : (4096:ℝ)≤r := by exact_mod_cast hr
  have sq := sq_sqrt (show 0≤(r:ℝ) by positivity)
  have root : 64≤√(r:ℝ) := by nlinarith [sqrt_nonneg (r:ℝ)]
  have cl := Nat.ceil_lt_add_one (sqrt_nonneg (r:ℝ))
  have low : 64≤⌈√(r:ℝ)⌉₊ := by exact_mod_cast root.trans (Nat.le_ceil _)
  have up : (B:ℝ)≤114*r*√(r:ℝ) := by
    dsimp [B]; push_cast; nlinarith [mul_le_mul_of_nonneg_left cl.le (show 0≤(112:ℝ)*r by positivity),
      mul_le_mul_of_nonneg_left root (show 0≤(r:ℝ) by positivity)]
  refine ⟨?_,?_,?_⟩
  · dsimp [B]; nlinarith [Nat.mul_le_mul_left (112*r) low]
  · have cap : √(r:ℝ)≤r := by nlinarith [mul_nonneg (sub_nonneg.mpr root) (sqrt_nonneg (r:ℝ))]
    exact_mod_cast (show 2*(B:ℝ)+r*(6500*r)≤1024*(r:ℝ)^3 by
      nlinarith [mul_le_mul_of_nonneg_left cap (show 0≤114*(r:ℝ) by positivity),
        mul_le_mul_of_nonneg_right rr (sq_nonneg (r:ℝ))])
  · calc
      _ ≤ 2*(16*(r:ℝ)^3*(114*r*√(r:ℝ)))^5 := by gcongr
      _ = (2*(16*114)^5:ℝ)*(r:ℝ)^20*((√(r:ℝ))^2)^2*√(r:ℝ) := by ring
      _ ≤ _ := by rw [sq]; ring_nf; gcongr; norm_num

end Round4.GuardPatterns
