import Round4.NamedDecoding
import Round4.SixteenBlocks

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.RendererRanks Round4.GuardPatterns Round4.GuardSampling
variable {K α : Type} [Field K] [Fintype K] [DecidableEq K] [DecidableEq α]
variable {M m d r h T : Nat} [NeZero M]

/-- A concrete collision on one named affine neighbour, at a specified
physical batch and current slot. The foreign shape is already selected. -/
structure FlagWitness {x : Fin (d+3) ≃ Option K} {a : Line K} (b : Neighbour x a)
    (embed : Point (d+3) K ↪ α) (q : Shape (d+1) M) (r h : Nat) (w : Guards x a ↪ Sites M)
    (cat : Finset (Shape (d+1) M)) (t : ZMod M) (j : Fin (d+2)) (c : Choice (Fin (d+2))) where
  F : Frame α d M
  G : Frame α d M
  roles : Option (Fin (d+2)) ≃ Fin (d+3)
  i : Fin (d+2)
  shape : F.shape=q
  fixedTime : F.shift=t
  rawF : RawGeometry r h F.shape
  rawG : RawGeometry r h G.shape
  balF : BalancedShape r F.shape
  balG : BalancedShape r G.shape
  anchor : F.bg 0=G.bg 0
  collision : F.literal.IsRotated G.literal
  common : F.res j=G.res i
  shared : roles (some i)=sharedIndex b
  guards : ∀ p, F.bg (site w p)=embed p.val
  labels : ∀ z, G.label z=embed (point x b.val (roles z))
  mob : finSuccEquiv' (sharedIndex b) (roles none)=some c.mobile
  mark : finSuccEquiv' (sharedIndex b) (roles (some 0))=c.mark
  properSweep : SweepMask G.phase
  selected : G.shape∈cat

namespace FlagWitness
variable {x : Fin (d+3) ≃ Option K} {a : Line K} {b : Neighbour x a} {embed : Point (d+3) K ↪ α}
variable {q : Shape (d+1) M} {w : Guards x a ↪ Sites M} {cat : Finset (Shape (d+1) M)}
variable {t : ZMod M} {j : Fin (d+2)} {c : Choice (Fin (d+2))}
variable (H : FlagWitness b embed q r h w cat t j c)
include H
noncomputable abbrev names := H.roles.trans (finSuccEquiv' (sharedIndex b))

theorem sharedName : H.names (some H.i)=none := by simp [names,H.shared]

theorem positions (l u) (atName : H.names l=some u) : H.F.bg (site w (privateGuards b u))=H.G.label l := by
  have idx := finSuccEquiv'_eq_some.mp atName
  rw [H.guards,H.labels]; change embed (point x b.val ((sharedIndex b).succAbove u))=_
  rw [idx]

theorem inWindow (start : ZMod M) (δ : ℤ) (time : t=start+δ) (small : |δ|≤(T:ℤ)) :
    StationaryWindowHit x a b embed q r h T start w c :=
  ⟨H.F,H.G,H.roles,H.i,j,δ,H.shape,H.rawF,H.rawG,H.balF,H.balG,H.anchor,H.collision,H.common,H.shared,
    H.fixedTime.trans time,small,H.guards,H.labels,H.mob,H.mark⟩

theorem localHit (hr : 4096≤r) (start : ZMod M) (δ : ℤ) (time : t=start+δ) (small : |δ|≤(T:ℤ))
    (room : 2*((T:ℤ)+1)≤6*((1000000*r:Nat):ℤ)+20) :
    possibleMobile q start b j c.mobile h r T w := by
  refine ⟨c,rfl,?_⟩; rw [← H.shape]
  exact local_of_collision H.F H.G H.rawF H.rawG H.balF H.balG hr H.anchor H.collision H.i j H.common
    _ H.names c H.sharedName H.mob H.mark H.positions (by simp) start δ (H.fixedTime.trans time) small room

theorem decoded : ∃ v∈cat, SingleTime q t j c.mobile (fun l => site w (privateGuards b l)) v := by
  refine ⟨H.G.shape,H.selected,?_⟩
  simpa only [H.shape,H.fixedTime] using named_decoding H.F H.G H.rawF H.rawG H.collision H.properSweep H.i j c.mobile H.common
    _ H.names H.sharedName H.mob H.positions

theorem coarse (hr : 4096≤r) (rk : d+3=r) :
    (timeCoeff (d+2) c:ZMod M)*(t+((q j).val:ZMod M))+
      (∑ s, (globalEntry (privateGuards b) (d+2) c s:ZMod M)*(w s).val) ∈
        signedBox M (112*r*⌈Real.sqrt (r:ℝ)⌉₊) := by
  have gate := labelled_window_gate (privateGuards b) w H.F H.G H.rawF H.rawG H.balF H.balG hr rk
    H.anchor H.collision H.i j H.common H.names c H.sharedName H.mob H.mark
    (fun l u pos => H.positions (some l) u pos) t 0 (by simp [H.fixedTime]) (T := 0) (by simp)
  simpa only [windowGate,H.shape,Nat.mul_zero,Nat.add_zero,Nat.zero_add,add_comm] using gate

theorem native (start : ZMod M) (δ : ℤ) (time : t=start+δ) (small : |δ|≤(T:ℤ))
    (room : 2*((T:ℤ)+1)≤6*((1000000*r:Nat):ℤ)+20) :
    referenceOffset q start j (fun l => site w (privateGuards b l)) c+(timeCoeff (d+2) c:ZMod M)*δ∈
      signedBox M (nativeRadius d (timeCoeff (d+2) c)) := by
  obtain ⟨keep,old,active,cut,res⟩ := private_erasure H.F H.G H.i j H.common _ H.names H.sharedName H.positions
  rw [← H.shape]
  exact native_window_condition H.F H.G H.rawF H.rawG keep old active H.collision _ j H.i H.common H.names c
    H.sharedName H.mob H.mark (fun l u pos => H.positions (some l) u pos) cut res (by simp)
    start δ (H.fixedTime.trans time) (D := T+1) (by push_cast; omega) (by exact_mod_cast room)

end FlagWitness
end Round4.AffineBlocks

