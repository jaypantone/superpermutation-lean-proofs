import Triad.TrueReply

/-! Agreement of arbitrary-cut decoding with the online command rule.
No virtual file, signal or earlier trial is supplied to the decoder
except the final file, final raw state and barrier prefix. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
universe u v w

namespace Device
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n i q : ℕ} {f : ℕ → Job}
  {time : ℕ} {v : ℕ → Virtual W Entry}

namespace Trace
variable {u : ℕ → C} (T : D.Trace H f time v K n u)
include T

theorem history (win : Window K H n f i q) (seed : Seed f i)
    (previous : ∀ k, k < q → u k = D.actual H f time v k) :
    Segment.History (D.segment H f time i (v q).raw (v (q+1)).R)
      (fun k => D.rawSheet f v (i-2+k))
      (fun k => u (i-2+k)) (q-i) := by
  have := win.lo
  have two := seed.two
  constructor
  · exact seed.homeD.1.trans seed.homeD.2.symm
  · change (f (i-2+1)).g = (f (i-2+1)).b
    rw [show i-2+1=i-1 by omega]
    exact seed.homeC.trans seed.reset.2.symm
  · intro k l
    exact T.probing win (j:=i-2+k) (by omega) (by omega) le_rfl
  intro k l
  rw [previous _ (by omega),show i-2+(k+2)=i+k by omega]
  exact T.ask win two (by omega : i+k ≤ q)

theorem authentic (qn : q < n) :
    D.cmd H f time v q = D.actual H f time v q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have win := T.walk.after_reset T.root qn
    have w := win.lo
    unfold cmd query
    split
    · next e =>
        change D.make f time q (v q).raw (v (q+1)).R 0 = _
        rw [T.inputs win w le_rfl]
        simp only [actual,ite_eq_right (show ¬ 2 ≤ q by omega)]
    · next large =>
        have seed := win.seeds T.root (by omega)
        have hist := T.history win seed (fun k l => by
          rcases T.choice k (by omega) with e|e
          · exact e.trans (ih k l (by omega))
          exact e)
        change (D.segment H f time (restart f q) (v q).raw (v (q+1)).R).decode
          (q-restart f q) = _
        rw [← hist.correct]
        have a := T.ask win seed.two (k:=q-restart f q) (by omega)
        rw [show restart f q+(q-restart f q)=q by omega] at a
        exact a

theorem online_command (qn : q < n) : u q = D.actual H f time v q := by
  rcases T.choice _ qn with h|h
  · exact h.trans (T.authentic qn)
  exact h

theorem step_decoded (qn : q < n) : (D.program H f time).Step q (v q) (v (q+1)) := by
  obtain ⟨a,b,e,m⟩ := T.step _ qn
  refine ⟨a,b,e,?_⟩
  rw [T.online_command qn,← T.authentic qn] at m
  unfold cmd at m
  rw [e] at m
  exact m

theorem path (qn : q ≤ n) : (D.program H f time).Path q (v 0) (v q) := by
  induction q with
  | zero => exact ⟨fun i l => by omega,rfl⟩
  | succ q ih => exact ⟨v q,ih (by omega),T.step_decoded qn⟩

theorem post (qn : q < n) :
    (D.query H f time q (v (q+1)).raw (v (q+1)).R).read =
      D.actual H f time v q := by
  obtain ⟨k,m⟩ := T.selected qn
  obtain ⟨x,y,_,_⟩ := T.step _ qn
  have eq := T.law.stable time T.walk T.root qn _ _ _ _ (v (q+1)).R x y m
  exact eq.command.symm.trans (T.authentic qn)

end Trace

/-- The online relation acts with the actual forecast from the job
two places earlier, rather than computing it by an inverse replay. -/
structure Online (D : Device W C A) (H : ℕ) (f : ℕ → Job) (time : ℕ)
    (v : ℕ → Virtual W Entry) (n : ℕ) : Prop where
  cut : ∀ q, q ≤ n → (D.layout H f).Cut q (v q).raw
  record : ∀ q, q < n → (v (q+1)).R = (D.program H f time).record q (v q)
  fire : ∀ q, q < n →
    (D.layout H f).Fire q (D.actual H f time v q) (v q).raw (v (q+1)).raw

theorem Trace.online {u : ℕ → C} (T : D.Trace H f time v K n u) : D.Online H f time v n where
  cut q l := by
    cases q with
    | zero => exact fun _ h => by omega
    | succ q => exact (T.step q l).2.1
  record _ l := (T.step _ l).2.2.1
  fire q l := by
    rw [← T.online_command l]
    exact T.selected l

end Device
end
end Barrier


