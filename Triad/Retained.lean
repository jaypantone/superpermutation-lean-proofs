import Triad.StationBijection

/-! A retained root requires both the projected initial test and
priority at every placement of the mobile. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Assemble
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m r c : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {L : List (Edge α g)} {E : Edge α g}

def Leads (F : Fleet α β) (R : Relays β g) (D : List α) (i : ℕ) :=
  ∃ A Z, D=word A Z ∧ Clean F.anchor A Z ∧ R.lead F.count (F.data Z)=some i

theorem leads_iff {A : Plan α g} {W : Gaps α g} (p : Clean F.anchor A W) :
    Leads F R (word A W) i ↔ R.lead F.count (F.data W)=some i := by
  refine ⟨?_,fun h => ⟨_,_,rfl,p,h⟩⟩
  rintro ⟨B,Z,e,q,b⟩
  obtain ⟨rfl,rfl⟩ := p.unique q e
  exact b

theorem wins_iff : Wins F R D ↔ ∃ i, Leads F R D i := by
  constructor
  · rintro ⟨_,_,_,h,r,w⟩; exact ⟨_,_,_,h,r,w⟩
  rintro ⟨_,_,_,h,r,w⟩; exact ⟨_,_,_,h,r,w⟩

theorem Point.Admitted.leads (n : a.Nodup) (h : P.Admitted F R a o i M)
    (e : m<a.length-1) : Leads F R (expand P m) i := by
  obtain ⟨k,f⟩ := locate (A:=P.A) (W:=P.W) (m:=m+1) (by omega)
    (by change _≤P.line.length;rw [card_line h.perm];exact e)
  obtain ⟨u,v,d,_,b⟩ := f.cut P.x
  have t := h.clean.insert (F.away _ _ h.mobile) d
  have r := ((put_perm _ P.x (m+1)).trans h.perm).nodup_iff.mpr n
  change (put (word P.A P.W) _ _).Nodup at r
  rw [expand,line,b,leads_iff t]
  rw [b] at r
  exact (h.claim.pay (F.insert (aside _ h.mobile d)).deletes h.pick
    (F.others (fun _ p => other_edit d (p _ h.mobile))) (F.unique r i)).1

def Started (F : Fleet α β) (B : Catalogue β g) (i : ℕ) (P : Point α g) :=
  ∃ M C, B.allowed i M C ∧ C.s=P.scan F i

theorem Contest.Claim.below (e : R.Claim F.count i M (F.data P.W)) : M≤F.load i P.W := by
  obtain ⟨_,Z,_,rfl,u,_⟩ := e
  intro j
  refine ((R.policy F.count).below Z i _ j).trans ?_
  unfold Fleet.load Passage.total
  apply sum_le_sum
  intro t w
  rw [Tracks.Policy.occupancy,Tracks.Policy.occupancy,u _ (mem_erase.mp w).1]

def Stalled (F : Fleet α β) (B : Catalogue β g) (i : ℕ) (P : Point α g) :=
  ∃ M C, B.allowed i M C ∧ M≤F.load i P.W ∧ C.t=P.scan F i ∧ ¬ ∃ H, B.allowed i M H ∧ H.s=P.scan F i

def picked (F : Fleet α β) (R : Relays β g) (a : List α) (o : α)
    (B : Catalogue β g) (i : ℕ) :=
  (station F a o i g).filter (fun P => Started F B i P ∧
    ∀ m<a.length-1, Leads F R (expand P m) i)

def failed (F : Fleet α β) (a : List α) (o : α) (B : Catalogue β g) (i : ℕ) :=
  (station F a o i g).filter (Stalled F B i)

namespace Roster
variable (h : Roster F R a o B L)
include h

theorem track (e : E∈L) : E.track<F.count := (h.get e).full.start.claim.1

theorem picked_start (e : E∈L) : E.s∈picked F R a o B E.track := by
  have p := h.get e
  have s := p.full.start
  refine mem_filter.mpr ⟨mem_station.mpr s.toSound,⟨_,_,p.matchPath,rfl⟩,?_⟩
  have q := (h.regular.active E.track E.mask (E.s.scan F E.track)).mpr
    ⟨_,p.matchPath,Or.inr ((p.from_start h.regular).map _)⟩
  exact fun _ l => Point.Admitted.leads h.nodup ⟨s.toSound,s.claim,q⟩ l

theorem failed_stop (e : E∈L) (d : E.t∉L.map Edge.s) : E.t∈failed F a o B E.track := by
  have p := h.get e
  have q := p.full.stop
  refine mem_filter.mpr ⟨mem_station.mpr q.toSound,_,_,p.matchPath,Contest.Claim.below (P:=E.t) q.claim,rfl,?_⟩
  rintro ⟨C,u,t⟩
  exact d (h.continuation q u t.symm)

end Roster
end
end Barrier.Lift

