import Triad.CountLetters

/-! Choose the track parameters and the common alphabet once, and
apply the local construction separately on all occupied tracks. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {α : Type} {a : List α} {x o : α} {n i j g S L A T D t M : ℕ}

theorem scale_ok (w : WindowSize S L a.length T) (d : a.Nodup) (v : o∈a) :
    Scale (trackFleet o w.space) a o (rejection S) (maxFee S) := by
  refine ⟨d,v,w.size,w.count,?_,rejection_bounds S,w.rate,?_⟩
  · intro i e
    have p := (w.strip e).positive
    obtain ⟨_,t⟩ := stock_count d w.space e p o
    rw [t.roster]
    exact p
  unfold maxFee
  positivity

theorem tracks_available (tune : Accuracy S L t D) (fine : 10000000000000000≤D)
    (w : WindowSize S L a.length T) (d : a.Nodup) :
    Provided a (rejection S) (maxFee S) := by
  obtain ⟨o,u,v⟩ := has_anchor d w.space
  refine all_supplied (scale_ok w d u) v (fixed_count d L T) (fun i => deal_exists _ _ _) ?_
  intro i e
  have p := w.strip e
  obtain ⟨_,m⟩ := stock_count d w.space e p.positive o
  refine supplied tune fine w.size u m p (w.paid e) (labels _) ?_
  change ((max 1 (amount a.length L i):ℕ):ℤ)=_
  rw [max_eq_right p.positive]

theorem all_large :
    ∃ (q C : ℝ) (K : ℕ), ∀ {α : Type} (a : List α), a.Nodup → K≤a.length → Provided a q C := by
  obtain ⟨S,L,t,y⟩ := tune 10000000000000000
  obtain ⟨K,z⟩ := windows S y.dilute
  refine ⟨rejection S,maxFee S,K,?_⟩
  intro α a h p
  obtain ⟨T,w⟩ := z _ p
  exact tracks_available y le_rfl w h

theorem upper_word : Assemble.Upper := by
  obtain ⟨q,C,K,h⟩ := all_large
  exact from_tracks ⟨q,C,K,fun a d v _ => h a d v⟩

end
end Barrier.Lift.Growth

