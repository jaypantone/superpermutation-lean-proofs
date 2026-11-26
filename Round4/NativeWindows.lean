import Round4.NativeMean

namespace Round4.GuardPatterns
open Finset Round4.Catalogue Round4.RendererRanks
variable {M d r h h' D T : Nat} [NeZero M] {α : Type} [DecidableEq α]
variable {J : Type} [Fintype J] [DecidableEq J]

omit [NeZero M] in
/-- Collect the centered native mean by fixed private names. The common
stationary coordinate may be the marked one. All ordinary-label orders
give the same scalar. -/
theorem collect_native (e : Option (Fin (d+2)) ≃ Option J) (c : Choice J)
    (mob : e none=some c.mobile) (mark : e (some 0)=c.mark) (t : ZMod M) (v : J → ZMod M) :
    RendererRanks.centered (fun l => (e (some l)).elim t v)=(timeCoeff (d+2) c:ZMod M)*t+
      ∑ u, (entry (d+2) c u:ZMod M)*v u := by
  have sum := Equiv.sum_comp e (fun o : Option J => o.elim t v)
  rw [Fintype.sum_option,Fintype.sum_option,mob] at sum
  change v c.mobile + ∑ i, (e (some i)).elim t v = t+∑ u, v u at sum
  have dot := dot_names (Function.Embedding.refl J) (d+2) c v
  simp only [Function.Embedding.refl_apply] at dot
  have ident : (∑ s, (globalEntry (Function.Embedding.refl J) (d+2) c s:ZMod M)*v s)=
      ∑ s, (entry (d+2) c s:ZMod M)*v s := sum_congr rfl (fun s _ => by
    have eq := at_name (k := d+2) (Function.Embedding.refl J) c s; simp only [Function.Embedding.refl_apply] at eq; rw [eq])
  unfold RendererRanks.centered; dsimp only
  rw [← ident,dot,mark]; unfold timeCoeff
  cases eq : c.mark <;> simp <;> linear_combination sum

def referenceOffset (q : Shape (d+1) M) (t : ZMod M) (j : Fin (d+2))
    (y : J → Fin M) (c : Choice J) : ZMod M :=
  (timeCoeff (d+2) c:ZMod M)*(((q j).val:ZMod M)+t)+
    ∑ u, (entry (d+2) c u:ZMod M)*(reference q t j (univ.image y) (y u):ZMod M)

def nativeRadius (d : Nat) (a : ℤ) := 9*(d+2)+a.natAbs*(d+5)

/-- The necessary native test expressed solely in the fixed bare
shape, the foreign block's own private guards, its slot/mobile/mark,
and the time displacement. No other block's guard enters the reference. -/
theorem native_window_condition (F G : Frame α d M) (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (keep : α → Bool) (old : ∀ i, keep (G.bg i)=true) (active : ∀ l, keep (G.label l)=false)
    (meet : F.literal.IsRotated G.literal) (y : J → Fin M) (j v : Fin (d+2)) (common : F.res j=G.res v)
    (e : Option (Fin (d+2)) ≃ Option J) (c : Choice J) (shared : e (some v)=none)
    (mob : e none=some c.mobile) (mark : e (some 0)=c.mark)
    (resident : ∀ l u, e (some l)=some u → F.bg (y u)=G.res l)
    (cut : ∀ s, keep (F.bg s)=true ↔ s∉univ.image y) (res : ∀ i, keep (F.res i)=true ↔ i≠j)
    (few : Fintype.card J≤d+2) (t : ZMod M) (δ : ℤ) (time : F.shift=t+δ)
    (span : |δ|+1≤(D:ℤ)) (room : 2*(D:ℤ)≤6*((1000000*r^2:Nat):ℤ)+20) :
    let a := timeCoeff (d+2) c
    referenceOffset F.shape t j y c+(a:ZMod M)*δ ∈ signedBox M (nativeRadius d a) := by
  let loc (l) := (e (some l)).elim 0 y
  have eq (l) (other : l≠v) : F.bg (loc l)=G.res l := by
    cases role : e (some l) with
    | none => exact False.elim (other (Option.some.inj (e.injective (role.trans shared.symm))))
    | some u => simpa [loc,role] using resident l u role
  have bound := native_reference_mean F G rf rg keep old active meet (univ.image y) j v loc common eq cut res
    (card_image_le.trans (by simpa using few)) t δ time span room
  let V (u) : ZMod M := reference F.shape t j (univ.image y) (y u)
  let z := ((F.shape j).val:ZMod M)+t
  have same (l : Fin (d+2)) : (if l=v then z else (reference F.shape t j (univ.image y) (loc l):ZMod M))=
      (e (some l)).elim z V := by
    by_cases hv : l=v
    · subst l; simp [shared]
    · cases role : e (some l) with
      | none => exact False.elim (hv (Option.some.inj (e.injective (role.trans shared.symm))))
      | some u => simp [hv,loc,role,V]
  have coef : sharedCoeff d v=timeCoeff (d+2) c := by
    have sameMark : c.mark=none ↔ v=0 := by rw [← mark,← shared,e.injective.eq_iff,Option.some.injEq,eq_comm]
    simp only [sharedCoeff,timeCoeff,sameMark]
  change RendererRanks.centered (fun l => if l=v then z else (reference F.shape t j (univ.image y) (loc l):ZMod M))+
    (sharedCoeff d v:ZMod M)*δ ∈ signedBox M (nativeRadius d (sharedCoeff d v)) at bound
  rw [funext same,collect_native e c mob mark,coef] at bound
  exact bound

/-- Two witnesses of the same choice and slot on one coherent lift are
at most 32r batches apart. The two reference tests use the same origin.
The inequality on the integer lift is essential for this conclusion. -/
theorem hull_diameter (d r M B : Nat) [NeZero M] (a Δ : ℤ) (base : ZMod M)
    (rk : d+3=r) (nz : a≠0) (small : |a*Δ|≤2*(B:ℤ))
    (room : 2*(B:ℤ)+2*nativeRadius d a<M)
    (first : base∈signedBox M (nativeRadius d a))
    (last : base+(a:ZMod M)*Δ∈signedBox M (nativeRadius d a)) : |Δ| ≤32*(r:ℤ) := by
  obtain ⟨e,he,eq⟩ := box_difference last first
  have eq0 : ((a*Δ-e:ℤ):ZMod M)=0 := by push_cast; linear_combination eq
  have length : |a*Δ-e|<(M:ℤ) := (abs_sub ..).trans_lt (by omega)
  have lift := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eq0) length
  have estimate : |a| * |Δ| ≤2*(9*((d:ℤ)+2)+|a| * ((d:ℤ)+5)) := by
    have ee : a*Δ=e := sub_eq_zero.mp lift
    rw [← abs_mul,ee]; dsimp [nativeRadius] at he; push_cast at he; linarith
  have one : 1≤|a| := by have := abs_pos.mpr nz; omega
  have budget : 2*(9*((d:ℤ)+2)+|a| * ((d:ℤ)+5))≤|a| * (32*(r:ℤ)) := by
    have dr : (r:ℤ)=d+3 := by exact_mod_cast rk.symm
    rw [dr]; nlinarith [mul_le_mul_of_nonneg_right one (show (0:ℤ)≤d by positivity)]
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr nz)).mp (estimate.trans budget)

end Round4.GuardPatterns

