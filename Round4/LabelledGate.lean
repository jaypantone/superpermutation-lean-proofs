import Round4.WindowMinor
import Round4.BlockCollisions

namespace Round4.GuardPatterns
open Finset Round4.Catalogue Round4.GuardSampling Round4.RendererRanks
variable {J S : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
variable {α : Type} [DecidableEq α] {M d r h h' B T : Nat} [NeZero M]

omit [NeZero M] in
/-- Sum each named private guard exactly once, remove the mobile, and
subtract the marked guard with its full weight when the mark is private. -/
theorem dot_names (names : J ↪ S) (k : Nat) (c : Choice J) (y : S → ZMod M) :
    (∑ s, (globalEntry names k c s:ZMod M)*y s) =
      (∑ j, y (names j))-y (names c.mobile)-
        c.mark.elim 0 (fun x => (k:ZMod M)*y (names x)) := by
  have one (s : S) : (globalEntry names k c s:ZMod M)*y s =
      ∑ j, if names j=s then (entry k c j:ZMod M)*y s else 0 := by
    simp [globalEntry,sum_mul,ite_mul]
  simp_rw [one]
  rw [sum_comm]
  simp only [Finset.sum_ite_eq,mem_univ,ite_true]
  have row (j : J) : (entry k c j:ZMod M)*y (names j) = y (names j)-
      (if j=c.mobile then y (names j) else 0)-
      (if c.mark=some j then (k:ZMod M)*y (names j) else 0) := by
    unfold entry; split_ifs <;> push_cast <;> ring
  simp_rw [row]
  rw [sum_sub_distrib,sum_sub_distrib]
  cases eq : c.mark <;> simp

omit [NeZero M] in
/-- Moving the tested time to its window start adds at most the time
coefficient times the window diameter, for arbitrary composite modulus. -/
theorem window_translate {v : ZMod M} {a δ : ℤ} (le : |δ|≤(T:ℤ))
    (hit : v+(a:ZMod M)*δ ∈ signedBox M B) : v∈signedBox M (B+a.natAbs*T) := by
  obtain ⟨e,he,eq⟩ := mem_image.mp hit
  have small : |e|≤(B:ℤ) := abs_le.mpr (mem_Icc.mp he)
  have wide : |e-a*δ|≤((B+a.natAbs*T:Nat):ℤ) := by
    push_cast
    exact (abs_sub ..).trans (by rw [abs_mul]; exact add_le_add small (mul_le_mul_of_nonneg_left le (abs_nonneg _)))
  have value : v=((e-a*δ:ℤ):ZMod M) := by push_cast; linear_combination -eq
  rw [value]; exact mem_signedBox _ _ wide

/-- A named collision on the two physical frames gives the actual
private-guard window gate. The foreign role bijection sends the shared
resident to none and the foreign mobile to its private name. -/
theorem labelled_window_gate (names : J ↪ S) (w : S ↪ Sites M) (F G : Frame α d M)
    (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape) (hr : 4096≤r) (roles : d+3=r)
    (anchor : F.bg 0=G.bg 0) (collision : F.literal.IsRotated G.literal)
    (i j : Fin (d+2)) (common : F.res j=G.res i)
    (e : Option (Fin (d+2)) ≃ Option J) (c : Choice J)
    (shared : e (some i)=none) (mob : e none=some c.mobile) (marked : e (some 0)=c.mark)
    (positions : ∀ l u, e (some l)=some u → F.bg (AffineBlocks.site w (names u))=G.res l)
    (t₀ : ZMod M) (δ : ℤ) (time : F.shift=t₀+δ) (span : |δ|≤(T:ℤ)) :
    windowGate names (fun p : Choice J × Fin (d+2) =>
      (timeCoeff (d+2) p.1:ZMod M)*(t₀+((F.shape p.2).val:ZMod M))) (d+2)
      (112*r*⌈Real.sqrt (r:ℝ)⌉₊) T w c j := by
  let index (o : Option J) : Fin M := o.elim 0 (fun u => AffineBlocks.site w (names u))
  let y (s : S) := (w s).val
  let v (o : Option J) := o.elim (0:ZMod M) (fun u => y (names u))
  have agree (o : Option J) : ((index o).val:ZMod M)=v o := by
    cases o with
    | none => simp [index,v]
    | some z => exact ZMod.natCast_zmod_val _
  have current (l) (other : l≠i) : F.bg (index (e (some l)))=G.res l := by
    cases h : e (some l) with
    | none => exact False.elim (other (Option.some.inj (e.injective (h.trans shared.symm))))
    | some u => exact positions l u h
  have gate := shared_stationary_gate F G rf rg bf bg hr roles anchor collision i j common
    (fun l => index (e (some l))) current
  dsimp only at gate
  simp_rw [agree] at gate
  have zero : v (e (some i))=0 := by rw [shared]; rfl
  have sm := Equiv.sum_comp e v
  rw [Fintype.sum_option,Fintype.sum_option] at sm
  rw [mob,← sum_erase_add (s := univ) (fun l => v (e (some l))) (mem_univ i),zero,add_zero] at sm
  change y (names c.mobile)+(∑ l∈univ.erase i, v (e (some l)))=0+∑ u, y (names u) at sm
  let a := timeCoeff (d+2) c
  have ifmark : c.mark=none ↔ i=0 := by
    rw [← marked,← shared,e.injective.eq_iff,Option.some.injEq,eq_comm]
  have coeff : (a:ZMod M)=(if i=0 then 1-((d+2:Nat):ZMod M) else 1) := by
    simp only [a,timeCoeff,ifmark]; split_ifs <;> push_cast <;> rfl
  have markTerm : c.mark.elim 0 (fun x => ((d+2:Nat):ZMod M)*y (names x))=
      (if i=0 then 0 else ((d+2:Nat):ZMod M)*v (e (some 0))) := by
    rw [marked]; cases m : c.mark with
    | none => simp [ifmark.mp m]
    | some u => simp [show i≠0 from fun h => by have := ifmark.mpr h; simp_all,v]
  apply window_translate (a := a) span
  change (∑ s, (globalEntry names (d+2) c s:ZMod M)*y s)+
    (a:ZMod M)*(t₀+((F.shape j).val:ZMod M))+(a:ZMod M)*δ ∈ _
  rw [dot_names,markTerm,coeff]
  convert gate using 1
  rw [time]; linear_combination -sm

end Round4.GuardPatterns

