import Round4.RendererRanks
import Round4.ProjectedGeometry

namespace Round4.RendererRanks
open Finset Real Round4.Catalogue CoefficientTwoPrecision
open StationaryCircle StationaryUpdate GuardCoordinates GuardPositions
open SuperpermutationUpperBound.Transport
variable {α : Type} [DecidableEq α] {M d r h : Nat} [NeZero M]

namespace Frame
variable (F : Frame α d M)

omit [DecidableEq α] in
theorem anchored_mem {x : Fin M} {z : α} (hz : z ∈ block F.bg F.res F.cuts x) : z ∈ F.anchored := by
  have mem : z ∈ F.stationary := List.mem_flatMap.mpr ⟨x,List.mem_finRange _,hz⟩
  exact (insertLetter_perm _ _ _).mem_iff.mpr (List.mem_cons_of_mem _ mem)

/-- At a physical cut, at most one resident in the endpoint block and
one inserted mobile precede the specified symbol. -/
theorem literal_index (raw : RawGeometry r h F.shape) (x : Fin M) (z : α)
    (hz : z ∈ block F.bg F.res F.cuts x) :
    ∃ b ≤ 2, F.anchored.idxOf z = x.val+(univ.filter fun i => (F.cuts i).val<x.val).card+b := by
  let part := block F.bg F.res F.cuts x
  let off := part.idxOf z
  have off_lt : off < part.length := List.idxOf_lt_length_iff.mpr hz
  have small : part.length ≤ 2 := by
    by_cases occupied : ∃ i, F.cuts i=x
    · obtain ⟨i,rfl⟩ := occupied
      simp [part,target_block _ _ _ (F.cuts_injective raw) i]
    · have empty : ∀ i, F.cuts i ≠ x := by simpa using occupied
      simp [part,block,controlsAt_empty _ _ empty]
  let pos := blockStart F.bg F.res F.cuts x + off
  have get : F.stationary[pos]? = some z := by
    change (render F.bg F.res F.cuts)[blockStart F.bg F.res F.cuts x+off]? = some z
    rw [render_getElem_block _ _ _ _ _ off_lt]
    exact congrArg some (List.getElem_idxOf off_lt)
  have valid : pos < F.stationary.length := by
    by_contra! bad
    rw [List.getElem?_eq_none (by omega)] at get
    contradiction
  rw [List.getElem?_eq_getElem valid] at get
  have index : F.stationary.idxOf z=pos := by
    rw [← Option.some.inj get]
    exact F.stationary_nodup.idxOf_getElem pos valid
  have mem : z ∈ F.stationary := List.mem_flatMap.mpr ⟨x,List.mem_finRange _,hz⟩
  obtain ⟨b,hb,ins⟩ := F.insertion_offset z mem
  refine ⟨off+b,by omega,?_⟩
  rw [ins,index]; dsimp [pos]; rw [block_start]; omega

theorem anchor_bound (raw : RawGeometry r h F.shape) : F.anchored.idxOf (F.bg 0) ≤ 2 := by
  obtain ⟨b,hb,eq⟩ := F.literal_index raw 0 (F.bg 0) ((mem_block ..).mpr (Or.inr rfl))
  simpa using eq.trans_le (by simpa using hb : (0:Fin M).val+
    (univ.filter fun i => (F.cuts i).val<(0:Fin M).val).card+b ≤ 2)

/-- Physical position against the linear interpolation of background rank
on the full circle of M+k+1 letters, including its mobile. -/
theorem rank_error (raw : RawGeometry r h F.shape) (bal : BalancedShape r F.shape)
    (x : Fin M) (z : α) (hz : z ∈ block F.bg F.res F.cuts x) :
    |(F.anchored.idxOf z:ℝ) - ((M+(d+2)+1:Nat):ℝ)/M*x.val| ≤ 26*√(r:ℝ)+3 := by
  obtain ⟨b,hb,e⟩ := F.literal_index raw x z hz
  have bp : (b:ℝ)≤2 := by exact_mod_cast hb
  have mpos : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have ratio : (x.val:ℝ)/M ≤ 1 := (div_le_one mpos).mpr (by exact_mod_cast x.isLt.le)
  have pos : 0≤(x.val:ℝ)/M := by positivity
  have id : ((M+(d+2)+1:Nat):ℝ)/M*x.val = x.val+(d+2)*((x.val:ℝ)/M)+(x.val:ℝ)/M := by
    push_cast; field_simp
  have disc := abs_le.mp (F.count_discrepancy raw bal x)
  rw [e,id,abs_le]; push_cast; constructor <;> linarith [show 0≤(b:ℝ) by positivity]

end Frame

private theorem anchored_difference {N : Nat} {u v : List α} (eq : u.IsRotated v)
    (nu : u.Nodup) (len : u.length=N) {z a : α} (hz : z∈u) (ha : a∈u) :
    ∃ t : ℤ, ((u.idxOf z:ℤ)-v.idxOf z)-((u.idxOf a:ℤ)-v.idxOf a)=(N:ℤ)*t := by
  obtain ⟨n,rfl⟩ := eq
  have rot (name : α) (hm : name∈u) := BackgroundPosition.rotate_position N u name len nu hm n
  have same : (((u.idxOf z:ℤ)-(u.rotate n).idxOf z):ZMod N) =
      (((u.idxOf a:ℤ)-(u.rotate n).idxOf a):ZMod N) := by
    have first := rot z hz
    have second := rot a ha
    simp only [BackgroundPosition.position,LiteralState.rotateLeft_eq_rotate] at first second
    push_cast; linear_combination -first+second
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  push_cast at same ⊢; exact same.symm

/-- Compare a physical named symbol in two coincident literal rows. The
integer witness accounts for a possible wrap at their common old anchor. -/
theorem compare_sites (F G : Frame α d M) {h' : Nat}
    (rf : RawGeometry r h F.shape) (rg : RawGeometry r h' G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape)
    (anchor : F.bg 0=G.bg 0) (collision : F.literal.IsRotated G.literal)
    (x y : Fin M) (z : α)
    (first : z∈block F.bg F.res F.cuts x) (second : z∈block G.bg G.res G.cuts y) :
    ∃ e : ℤ, |e| ≤ 52*⌈√(r:ℝ)⌉₊+8 ∧ (x.val:ZMod M)=y.val+e := by
  let N := M+(d+2)+1
  let slope : ℝ := N/M
  have mpos : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have bigger : (1:ℝ) ≤ slope := (one_le_div mpos).mpr (by exact_mod_cast (show M≤N by dsimp [N]; omega))
  have scale : slope*M=N := div_mul_cancel₀ _ mpos.ne'
  have c := F.anchored_rotates.trans (collision.trans G.anchored_rotates.symm)
  have am : F.bg 0 ∈ F.anchored := F.anchored_mem ((mem_block _ _ _ 0 _).mpr (Or.inr rfl))
  obtain ⟨w,ew⟩ := anchored_difference c F.anchored_nodup F.anchored_length (F.anchored_mem first) am
  rw [anchor] at ew
  let e : ℤ := (x.val:ℤ)-y.val-(M:ℤ)*w
  have leF : (F.anchored.idxOf (G.bg 0):ℝ) ≤ 2 := by rw [← anchor]; exact_mod_cast F.anchor_bound rf
  have leG : (G.anchored.idxOf (G.bg 0):ℝ) ≤ 2 := by exact_mod_cast G.anchor_bound rg
  have phys : ((F.anchored.idxOf z:ℝ)-G.anchored.idxOf z)-
      ((F.anchored.idxOf (G.bg 0):ℝ)-G.anchored.idxOf (G.bg 0))=(N:ℝ)*w := by exact_mod_cast ew
  have ef : |(F.anchored.idxOf z:ℝ)-slope*x.val|≤26*√(r:ℝ)+3 := F.rank_error rf bf x z first
  have eg : |(G.anchored.idxOf z:ℝ)-slope*y.val|≤26*√(r:ℝ)+3 := G.rank_error rg bg y z second
  have id : slope*(e:ℝ)=slope*x.val-slope*y.val-(N:ℝ)*w := by
    dsimp [e]; push_cast; rw [← scale]; ring
  have bound : |slope*(e:ℝ)|≤52*√(r:ℝ)+8 := by
    rw [id,abs_le]; obtain ⟨fl,fu⟩ := abs_le.mp ef; obtain ⟨gl,gu⟩ := abs_le.mp eg
    constructor <;> linarith [show 0≤(F.anchored.idxOf (G.bg 0):ℝ) by positivity,
      show 0≤(G.anchored.idxOf (G.bg 0):ℝ) by positivity]
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤slope)] at bound
  have cap : |(e:ℝ)| ≤ 52*(⌈√(r:ℝ)⌉₊:ℝ)+8 := by
    have lower := mul_le_mul_of_nonneg_right bigger (abs_nonneg (e:ℝ))
    linarith [Nat.le_ceil (√(r:ℝ))]
  refine ⟨e,by exact_mod_cast cap,?_⟩
  dsimp [e]; push_cast; simp

end Round4.RendererRanks
