import Triad.Concrete

/-! Site coordinates within the physical layout. Integer spacings may
be increased arbitrarily to allow padding between active sites. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Circle Triad

structure Floor (U : Type*) (s t : ℕ) extends Arena where
  spot : Box → U → Site s t → ℕ
  depth : ∀ z u, ∀ i j : Site s t, i.1.level < j.1.level → spot z u i < spot z u j
  index : ∀ z u a, ∀ i j : Fin t, i < j → spot z u (a,i) < spot z u (a,j)

namespace Floor
variable {s t : ℕ} {U : Type*} (F : Floor U s t) (z : Box) (u : U)
def portion : Placement s t where
  gap x i := F.spot z u (atSlot x i)
  depths _ _ _ _ h := F.depth z u _ _ h
  prefix_eq x y i j le e f := by
    unfold atSlot
    rw [key_eq (y:=y) _ e,le,f]
  order x y i j le e f := by
    unfold atSlot
    rw [key_eq (y:=y) _ e,le]
    exact F.index z u _ _ _ f

theorem sectionAt {x : Tag s} {i : Site s t} (e : key x i.1.level = i.1) :
    F.spot z u i = (F.portion z u).gap x (coord i) :=
  congrArg (F.spot z u) (site_eq e).symm

end Floor

namespace Kit
open Marker

variable {α U D : Type*} {s t : ℕ} {P : Kit α U D s t} {K : Arity} {H : ℕ}
  {p : Job} {f : ℕ → Job} {q h : ℕ} {x y : P.State} {c : D} {i : Site s t}

/-- A command selects the same section when the candidate's physical
box and command agree. This allows any aliases between command names. -/
def SectionRule (P : Kit α U D s t) := ∀ p r : Job, ∀ c h,
  p.box h=r.box h → P.choose p c h=P.choose r c h

def coordinate (P : Kit α U D s t) (F : Floor U s t) (p : Job) (c : D)
    (h : ℕ) (i : Site s t) :=
  F.spot (p.box h) (P.choose p c h) i

def Takes (P : Kit α U D s t) (p : Job) (c : D) (h : ℕ) (i : Site s t) (x y : P.State) :=
  P.out p c h x i ∧ y.val=x.val.turn (p.box h) (P.choose p c h) (which p h) i

theorem Takes.spin (d : P.Takes p c h i x y) :
    Spin P p h (P.choose p c h) i x y :=
  ⟨(P.tray _).full _ _ (emit.live d.1) i.2,(P.band _ _ _ (emit.live d.1)).1,d.2⟩

theorem Takes.leaving (d : P.Takes (f q) c h i x y)
    (at_h : ((P.device K H).layout H f).At q c h x y) :
    Departs (P.bank (f q) x c) (f q).g h (coord i) := by
  refine ⟨at_h.lo,d.1.2,?_⟩
  intro r lo hi z
  exact at_h.skip _ lo hi ((forward_iff (K:=K) (H:=H)).mpr (emits_iff.mpr z))

theorem Takes.entering (d : P.Takes (f q) c h i x y)
    (at_h : ((P.device K H).layout H f).At q c h x y) :
    Arrives (P.bank (f q) y c) (f q).g h (coord i) :=
  inverse_at (d.spin.cross rfl _) (d.leaving at_h)

/-- Only allocated, active sites have to be real gaps. The slots
assigned for the sake of extending the order across padding are not
required to be real. No placement is imposed on phantom addresses. -/
def Displayed (P : Kit α U D s t) (F : Floor U s t) (p : Job) (H : ℕ) :=
  ∀ h, p.d ≤ h → h ≤ H → ∀ u i, (u,i) ∈ (P.tray (p.box h)).sites →
    F.inside (p.box h) (F.spot (p.box h) u i)

theorem bank_eq (L : P.SectionRule) {r : Job} (e : p.box=r.box) (x : P.State) (c : D) :
    P.bank p x c = P.bank r x c := by
  funext k
  simp only [bank,boxBoard,allow,e,L p r c k (congrFun e k)]

end Kit
end
end Barrier

