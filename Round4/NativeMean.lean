import Round4.ReferenceRanks
import Round4.WindowGeometry

namespace Round4.RendererRanks
open Finset Round4.Catalogue Round4.GuardPatterns
variable {M d r h h' D : Nat} [NeZero M] {α : Type} [DecidableEq α]

def centered {R : Type} [CommRing R] (v : Fin (d+2) → R) : R :=
  (∑ i, v i)-((d+2:Nat):R)*v 0

def sharedCoeff (d : Nat) (i : Fin (d+2)) : ℤ := if i=0 then 1-((d+2:Nat):ℤ) else 1

private theorem center_add {R : Type} [CommRing R] (u v : Fin (d+2) → R) :
    centered (fun i => u i+v i)=centered u+centered v := by
  unfold centered; rw [sum_add_distrib]; ring

private theorem center_spike {R : Type} [CommRing R] (i : Fin (d+2)) (z : R) :
    centered (fun l => if l=i then z else 0)=(sharedCoeff d i:R)*z := by
  by_cases atZero : i=0
  · subst i; simp [centered,sharedCoeff]; ring
  · simp [centered,sharedCoeff,atZero,Ne.symm atZero]

/-- A native phased vector has centered sum bounded by the number of
stationary letters. The rotation introduced by erasing foreign names
from the current row cancels in this sum. -/
theorem native_mean (F G : Frame α d M) (rg : RawGeometry r h G.shape)
    (keep : α → Bool) (old : ∀ i, keep (G.bg i)=true) (active : ∀ j, keep (G.label j)=false)
    (meet : F.literal.IsRotated G.literal) :
    centered (fun i => (erasedRank keep (G.res i) F.anchored:ZMod M)) ∈ signedBox M (2*(d+2)) := by
  obtain ⟨t,eq⟩ := foreign_erased_ranks F G rg keep old active meet
  have z := rg.coding.gaps.shortSum
  have pos := bias_nonneg G.shape
  have id : centered (fun i => (erasedRank keep (G.res i) F.anchored:ZMod M)) =
      ((signedMean G.phase + bias G.shape:ℤ):ZMod M) := by
    unfold centered; simp_rw [eq]
    rw [sum_add_distrib,sum_add_distrib,rg.coding.gaps.anchor,Int.cast_add,cast_bias,cast_signedMean]
    simp [phaseSum]; ring
  rw [id]; apply mem_signedBox; have h := signedMean_bounds G.phase; rw [abs_le]; push_cast; omega

private theorem center_noise (e : Fin (d+2) → ℤ) (v : Fin (d+2))
    (static : ∀ l, l≠v → |e l|≤4) (moving : |e v|≤(d:ℤ)+5) :
    |centered e|≤8*((d:ℤ)+2)+(sharedCoeff d v).natAbs*((d:ℤ)+5) := by
  let rest (l : Fin (d+2)) := if l=v then 0 else e l
  have split : e = fun l => rest l+(if l=v then e v else 0) := by funext l; by_cases h : l=v <;> simp [rest,h]
  have small (l) : |rest l|≤4 := by by_cases h : l=v <;> simp [rest,h,static]
  have summed : |∑ l, rest l|≤((d:ℤ)+2)*4 := (abs_sum_le_sum_abs _ _).trans (by
    simpa using sum_le_sum (s := univ) (fun l _ => small l))
  have r0 : |centered rest|≤8*((d:ℤ)+2) := by
    unfold centered; apply (abs_sub ..).trans; rw [abs_mul,abs_of_nonneg (by positivity : 0≤((d+2:Nat):ℤ))]
    push_cast; nlinarith [mul_le_mul_of_nonneg_left (small 0) (show (0:ℤ)≤d+2 by positivity)]
  conv_lhs => rw [split,center_add,center_spike]
  apply (abs_add_le ..).trans; rw [abs_mul,Int.natCast_natAbs]; simp only [Int.cast_id]
  exact add_le_add r0 (mul_le_mul_of_nonneg_left moving (abs_nonneg _))

/-- Equation for local reference ranks of one actual collision, before
the foreign catalogue is sampled. Only the shared coordinate has a time
term. The static errors are uniform for the full window. -/
theorem native_reference_mean (F G : Frame α d M) (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (keep : α → Bool) (old : ∀ i, keep (G.bg i)=true) (active : ∀ j, keep (G.label j)=false)
    (meet : F.literal.IsRotated G.literal) (privateSites : Finset (Fin M)) (j v : Fin (d+2))
    (loc : Fin (d+2) → Fin M) (common : F.res j=G.res v)
    (resident : ∀ l, l≠v → F.bg (loc l)=G.res l)
    (cut : ∀ s, keep (F.bg s)=true ↔ s∉privateSites) (res : ∀ i, keep (F.res i)=true ↔ i≠j)
    (few : privateSites.card≤d+2) (t : ZMod M) (δ : ℤ) (time : F.shift=t+δ)
    (span : |δ|+1≤(D:ℤ)) (room : 2*(D:ℤ)≤6*((1000000*r:Nat):ℤ)+20) :
    let ref (l : Fin (d+2)) : ZMod M := if l=v then ((F.shape j).val:ZMod M)+t
      else (reference F.shape t j privateSites (loc l):ZMod M)
    centered ref+(sharedCoeff d v:ZMod M)*δ ∈ signedBox M (10*(d+2)+(sharedCoeff d v).natAbs*(d+5)) := by
  intro ref
  let y (l : Fin (d+2)) := erasedRank keep (G.res l) F.anchored
  obtain ⟨u,hu,atShared⟩ := shared_reference F rf keep privateSites j t δ cut few time
  let e (l : Fin (d+2)) : ℤ := if l=v then u else (y l:ℤ)-reference F.shape t j privateSites (loc l)
  have es (l) (ne : l≠v) : |e l|≤4 := by
    simp only [e,ite_eq_right ne,y,← resident l ne]
    exact static_reference F rf keep privateSites j (loc l) t δ cut res time span room
  have ev : |e v|≤(d:ℤ)+5 := by simpa [e] using hu
  have eq : (fun l => (y l:ZMod M))=fun l => (ref l+(e l:ZMod M))+
      (if l=v then (δ:ZMod M) else 0) := by
    funext l; by_cases hl : l=v
    · subst l; simp only [e,ref,ite_true,y,← common]; rw [atShared]; ring
    · simp [ref,e,hl]
  have tested := native_mean F G rg keep old active meet
  change centered (fun l => (y l:ZMod M))∈_ at tested
  rw [eq,center_add,center_add,center_spike] at tested
  have cast : centered (fun l => (e l:ZMod M))=((centered e:ℤ):ZMod M) := by simp [centered]
  rw [cast] at tested
  obtain ⟨w,hw,he⟩ := mem_image.mp tested
  have wc : |w|≤((2*(d+2):Nat):ℤ) := abs_le.mpr (mem_Icc.mp hw)
  have ec := center_noise e v es ev
  have result : centered ref+(sharedCoeff d v:ZMod M)*δ=((w-centered e:ℤ):ZMod M) := by
    push_cast; linear_combination -he
  rw [result]; apply mem_signedBox; apply (abs_sub ..).trans
  push_cast at *; linarith

end Round4.RendererRanks
