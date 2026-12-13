import Triad.Floor

/-! The collision test on actual pair-board turns. The section identity
only uses the ledger increment and the ordinary local data. No equality
of the commands, starts or stopping heights is supplied. -/
namespace Barrier.Kit
noncomputable section
open Timeline Timeline.Job Marker Ledger Circle Triad

variable {α U D : Type*} {s w : ℕ} {P : Kit α U D s w} {K : Arity} {H : ℕ}
  {f g : ℕ → Job} {n m time q h k t : ℕ} {v z : ℕ → Virtual P.State Entry}
  {i j l : Site s w} {u : U} {d : Demand} {a b : ℕ → D}

/-- Only an equality of the physical increments is required for
identifying the section. In particular amounts for absent records
are never compared. -/
def EquivalentPayment (time : ℕ) (d e : Demand) :=
  d.page=e.page ∧ deposit (time+62) d.page.retire d.amount =
    deposit (time+62) e.page.retire e.amount

theorem no_meeting (F : Floor U s w) (sections : P.SectionRule)
    (displays : P.Displayed F (f q) H)
    (X : (P.device K H).Challenge H K time n m q h t f g v z a b d)
    (back : P.Takes (f q) (a q) h l (v q).raw (v (q+1)).raw)
    (out : P.Takes (g q) (b q) k j (z q).raw (z (q+1)).raw)
    (selected : ((P.device K H).layout H g).At q (b q) k (z q).raw (z (q+1)).raw)
    (alt : Spin P (f q) t u i (z q).raw (v (q+1)).raw)
    (pay : EquivalentPayment (time+q) d ((P.device K H).demand H g time z q) →
      P.choose (g q) (b q) t = u)
    (ax by' : ℕ) (prev : F.toArena.Prev f q ax) (post : F.toArena.NextSite f n q by')
    (rowX : Visits ax (P.coordinate F (g q) (b q) k j) ⟨F.spot ((f q).box t) u i,2⟩)
    (rowY : Visits (P.coordinate F (f q) (a q) h l) by' ⟨F.spot ((f q).box t) u i,0⟩) :
    False := by
  have placed : Rows F.toArena f n q k t h ax (P.coordinate F (g q) (b q) k j)
      (F.spot ((f q).box t) u i) (P.coordinate F (f q) (a q) h l) by' := by
    have l := (X.left.walk.legal _ X.qn).first
    have d : (f q).g ≤ k := by rw [X.sync.start]; exact selected.lo
    refine ⟨prev,?_,displays _ X.live X.high _ _ alt.active,
      displays _ (Nat.le_trans l X.actual.lo) X.actual.hi _ _ back.spin.active,post,d,rowX,rowY⟩
    unfold coordinate
    have inUse := out.spin.active
    rw [← X.sync.sites] at inUse
    rw [← X.sync.sites]
    exact displays _ (Nat.le_trans l d) selected.hi _ _ inUse
  have depart := out.leaving selected
  rw [← X.sync.start,← bank_eq sections X.sync.sites] at depart
  obtain ⟨lo,hi⟩ := X.detect.1
  have pos := placed.meeting X.left.walk X.qn lo hi X.actual.lo
    (X.actual.le_bound (X.left.law.good X.left.walk X.qn) (X.left.step _ X.qn).2.1)
  have dh := Nat.le_trans (X.left.walk.legal _ X.qn).first X.actual.lo
  have ht : t≤h := le_of_not_gt fun r => pos.ordered.2.asymm (placed.earlier_height dh r)
  have eq := X.command ht
  apply X.separate (i:=coord i) placed (P.bank (f q) (z q).raw)
    (P.bank (f q) (v (q+1)).raw) depart (back.entering X.actual)
  intro copy value
  have own := pay ⟨copy,value⟩
  have id := (sections (f q) (g q) (b q) t (congrFun X.sync.sites t)).trans own
  refine ⟨alt.cross id _,F.portion ((f q).box t) u,F.sectionAt _ _ alt.prefix.1,?_,?_⟩
  · intro e
    subst k
    unfold coordinate
    rw [own,← X.sync.sites]
    exact F.sectionAt _ _ out.spin.prefix.1
  intro e
  subst h
  unfold coordinate
  rw [eq,id]
  exact F.sectionAt _ _ back.spin.prefix.2

end
end Barrier.Kit

