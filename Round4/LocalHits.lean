import Round4.PrivateTester
import Round4.NativeGaps

namespace Round4.GuardPatterns
open Finset Round4.Catalogue Round4.RendererRanks Round4.GuardSampling
variable {M d r h h' T D : Nat} [NeZero M] {α : Type} [DecidableEq α]
variable {J : Type} [Fintype J] [DecidableEq J]

def testerRadius (d T : Nat) (a : ℤ) := nativeRadius d a+a.natAbs*T+3*(d+2)

/-- The local probability calculation uses only the private guard
placement, a fixed current bare shape, and the foreign mobile and mark. -/
def LocalHit (q : Shape (d+1) M) (y : J → Fin M) (j : Fin (d+2)) (c : Choice J)
    (t : ZMod M) (h r T : Nat) : Prop :=
  let a := timeCoeff (d+2) c
  referenceOffset q t j y c∈signedBox M (nativeRadius d a+a.natAbs*T) ∧
    ∀ u, u≠c.mobile → c.mark≠some u → ((y u).val:ZMod M)∉precedingArc
      (c.mark.elim (((q j).val:ZMod M)+t-(T:ZMod M)) (fun z => ((y z).val:ZMod M))) (h-4*r-2*T)

omit [DecidableEq J] in
/-- Keeping the foreign background removes precisely its private names
and the one shared resident from the current stationary frame. -/
theorem private_erasure (F G : Frame α d M) (v j : Fin (d+2)) (common : F.res j=G.res v)
    (y : J → Fin M) (e : Option (Fin (d+2)) ≃ Option J) (shared : e (some v)=none)
    (positions : ∀ l u, e l=some u → F.bg (y u)=G.label l) :
    ∃ keep : α → Bool, (∀ i, keep (G.bg i)=true) ∧ (∀ i, keep (G.label i)=false) ∧
      (∀ s, keep (F.bg s)=true ↔ s∉univ.image y) ∧ (∀ i, keep (F.res i)=true ↔ i≠j) := by
  classical
  let keep (z : α) := decide (∀ k, G.label k≠z)
  have old (i) : keep (G.bg i)=true := decide_eq_true_iff.mpr (fun k => G.separate k i)
  have active (i) : keep (G.label i)=false := decide_eq_false_iff_not.mpr (fun inv => inv i rfl)
  have cut (s) : keep (F.bg s)=true ↔ s∉univ.image y := by
    rw [show keep (F.bg s)=true ↔ ∀ k, G.label k≠F.bg s from decide_eq_true_iff]
    constructor
    · intro all has; obtain ⟨u,_,rfl⟩ := mem_image.mp has
      exact all (e.symm (some u)) (positions _ u (e.apply_symm_apply _)).symm
    · intro out k eq
      cases role : e k with
      | none =>
        have id := e.injective (role.trans shared.symm)
        subst k; exact F.separate (some j) s (common.trans eq)
      | some u => exact out (mem_image.mpr ⟨u,mem_univ _,F.bg.injective ((positions k u role).trans eq)⟩)
  have res (i) : keep (F.res i)=true ↔ i≠j := by
    rw [show keep (F.res i)=true ↔ ∀ k, G.label k≠F.res i from decide_eq_true_iff]
    constructor
    · intro all ij; subst i; exact all (some v) common.symm
    · intro ne k eq
      cases role : e k with
      | none =>
        obtain rfl := e.injective (role.trans shared.symm)
        exact ne (Option.some.inj (F.label.injective (eq.symm.trans common.symm)))
      | some u => exact F.separate (some i) (y u) (eq.symm.trans (positions k u role).symm)
  exact ⟨keep,old,active,cut,res⟩

/-- Actual equality of the two rendered rows implies the native/gap
event. The keep predicate and both erasure identities are derived from
the named private guards and the one shared resident. -/
theorem local_of_collision (F G : Frame α d M) (rf : RawGeometry r h' F.shape) (rg : RawGeometry r h G.shape)
    (bf : BalancedShape r F.shape) (bg : BalancedShape r G.shape) (hr : 4096≤r)
    (anchor : F.bg 0=G.bg 0) (meet : F.literal.IsRotated G.literal)
    (v j : Fin (d+2)) (common : F.res j=G.res v) (y : J → Fin M)
    (e : Option (Fin (d+2)) ≃ Option J) (c : Choice J) (shared : e (some v)=none)
    (mob : e none=some c.mobile) (mark : e (some 0)=c.mark)
    (positions : ∀ l u, e l=some u → F.bg (y u)=G.label l) (few : Fintype.card J≤d+2)
    (t : ZMod M) (δ : ℤ) (time : F.shift=t+δ) (span : |δ|≤(T:ℤ))
    (room : 2*((T:ℤ)+1)≤6*((1000000*r^2:Nat):ℤ)+20) :
    LocalHit F.shape y j c t h r T := by
  classical
  obtain ⟨keep,old,active,cut,res⟩ := private_erasure F G v j common y e shared positions
  have residents (l u) (he : e (some l)=some u) := positions (some l) u he
  have native := native_window_condition F G rf rg keep old active meet y j v common e c shared mob mark
    residents cut res few t δ time (D := T+1) (by push_cast; omega) (by exact_mod_cast room)
  exact ⟨window_translate span native,private_empty_arc F G rf rg bf bg hr anchor meet v j common y e c
    shared mob mark residents t δ time span⟩

def testerOffset (q : Shape (d+1) M) (y : J → Fin M) (j : Fin (d+2)) (c : Choice J)
    (t : ZMod M) (u : J) : ZMod M :=
  (timeCoeff (d+2) c:ZMod M)*(((q j).val:ZMod M)+t)+∑ i∈univ.erase u,
    (entry (d+2) c i:ZMod M)*(reference q t j ((univ.erase u).image y) (y i):ZMod M)

omit [NeZero M] in
theorem offset_congr (q : Shape (d+1) M) (y y' : J → Fin M) (j : Fin (d+2)) (c : Choice J)
    (t : ZMod M) (u : J) (same : ∀ l, l≠u → y l=y' l) :
    testerOffset q y j c t u=testerOffset q y' j c t u := by
  have img := image_congr (s := univ.erase u) (fun i hi => same i (ne_of_mem_erase hi))
  unfold testerOffset; rw [img]; congr 1; exact sum_congr rfl (fun i hi => by rw [same i (ne_of_mem_erase hi)])

omit [NeZero M] in
/-- A unit tester contributes just its own bare site to an interval test
whose offset uses the remaining guard sites. -/
theorem local_tester (q : Shape (d+1) M) (y : J → Fin M) (j : Fin (d+2)) (c : Choice J)
    (t : ZMod M) (few : Fintype.card J≤d+2) (u : J) (unit : entry (d+2) c u=1)
    (hit : LocalHit q y j c t h r T) :
    let others := (univ.erase u).image y
    let a := timeCoeff (d+2) c
    let fixed := (a:ZMod M)*(((q j).val:ZMod M)+t)+∑ i∈univ.erase u,
      (entry (d+2) c i:ZMod M)*(reference q t j others (y i):ZMod M)
    ((y u).val:ZMod M)+fixed ∈ signedBox M (testerRadius d T a) := by
  intro others a fixed
  obtain ⟨e,le,eq⟩ := drop_tester q t j y c u unit few
  have gate := hit.1
  rw [eq] at gate
  obtain ⟨v,hv,atV⟩ := mem_image.mp gate
  have small := abs_le.mpr (mem_Icc.mp hv)
  have value : ((y u).val:ZMod M)+fixed=((v-e:ℤ):ZMod M) := by push_cast; dsimp [fixed,others,a]; linear_combination -atV
  rw [value]; apply mem_signedBox; apply (abs_sub ..).trans
  dsimp only [testerRadius,a]; push_cast at *; linarith

end Round4.GuardPatterns

