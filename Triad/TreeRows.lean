import Triad.JobBox

/-! Disjointness for tree jobs on tagged pair boards. This combines
arbitrary-cut replay, physical markers and ledger, the three weak
signals, chronological matching inside a prefix section and the
circular endpoint test. -/
namespace Barrier.Kit
noncomputable section
open Timeline Timeline.Job Marker Ledger Circle Triad

variable {α U D : Type*} {s w : ℕ} {P : Kit α U D s w} {K : Arity} {H : ℕ}
  {f g : ℕ → Job} {n m T T' q r h k t : ℕ} {v z : ℕ → Virtual P.State Entry}
  {i j l : Site s w} {u : Job} {d : Demand} {a b : ℕ → D} {c : U}
  {assign : Box → Ticket → U} {hidden : Latent}

theorem different (F : Floor U s w) (sections : P.SectionRule)
    (V : (P.device K H).Trace H f T v K n a) (Z : (P.device K H).Trace H g T' z K m b)
    (A : Script K H n f) (B : Script K H m g)
    (qn : q<n) (rm : r<m) (ct : T<64) (ct' : T'<64)
    (displays : P.Displayed F (f q) H)
    (cal : P.Calibrated assign K g T' hidden r)
    (incoming : ((P.device K H).layout H f).At q (a q) h (v q).raw (v (q+1)).raw)
    (back : P.Takes (f q) (a q) h l (v q).raw (v (q+1)).raw)
    (outgoing : ((P.device K H).layout H g).At r (b r) k (z r).raw (z (r+1)).raw)
    (out : P.Takes (g r) (b r) k j (z r).raw (z (r+1)).raw)
    (alt : Spin P u t c i (z r).raw (v (q+1)).raw)
    (marks : Marked P assign (f q) (g r) u K H t (T+q) (T'+r)
      (z r).raw (v (q+1)).raw c d hidden)
    (paid : Apply (T'+r) ((P.device K H).spool H g T' z r)
      ((P.device K H).spool H f T v (q+1)) d)
    (ax by' : ℕ) (prev : F.toArena.Prev g r ax) (post : F.toArena.NextSite f n q by')
    (rowX : Visits ax (P.coordinate F (g r) (b r) k j) ⟨F.spot (u.box t) c i,2⟩)
    (rowY : Visits (P.coordinate F (f q) (a q) h l) by' ⟨F.spot (u.box t) c i,0⟩) :
    False := by
  obtain ⟨pos,clock,X⟩ := Device.identified_challenge V Z A B qn rm ct ct' rfl
    (P.causal K H) incoming (alt.rotation K H) (marks.identifies alt) paid
  subst r
  subst T'
  have box := ((marks.identifies alt).verified (A.legal _ qn)).2.1
  have other := alt.relabel box
  have cut := Device.preserved A.toWalk qn (V.step q qn).1
    (V.law.rotation incoming.chosen) (other.rotation K H)
  have eq := Device.read_job V.law A B qn rm cut (Z.step q rm).1 le_rfl le_rfl
  have pay : EquivalentPayment (T+q) d ((P.device K H).demand H g T z q) →
      P.choose (g q) (b q) t = c := by
    intro ok
    have lo : (g q).d ≤ t := X.sync.level ▸ X.live
    rw [assigned cal Z rm lo,marks.used alt (A.legal q qn) eq ok]
  have prev' : F.toArena.Prev f q ax := by
    rcases prev with e|⟨p,j,pq,e⟩
    · exact Or.inl e
    right
    refine ⟨p,j,pq,?_⟩
    rw [X.sync.past p pq]
    exact e
  rw [← box] at rowX rowY
  exact no_meeting F sections displays X back out outgoing other pay ax by' prev' post rowX rowY

end
end Barrier.Kit

