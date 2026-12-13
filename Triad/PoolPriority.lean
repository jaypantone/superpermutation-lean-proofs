import Triad.Pool

/-! If no track wins, all tests with no later winner fail.
If track i wins, every earlier test fails when supplied i as its
later winner. This avoids exposing random suffix masks. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage
variable {α : Type} {β : ℕ→Type} {g k i j : ℕ} {a D : List α} {o : α} {P : Point α g}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {q C : ℝ}
  {d : Pool β g k}

theorem no_tests {α : Type} {test : α → ℕ → Option ℕ → Prop}
    [∀ x i j, Decidable (test x i j)] {x : α} {L : List ℕ}
    (h : winner test x L=none) : ∀ i∈L, ¬ test x i none := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [winner] at h
    split at h
    · contradiction
    next t => exact List.forall_mem_cons.mpr ⟨by rwa [h] at t,ih h⟩

namespace Pool
def Fair (d : Pool β g k) (F : Fleet α β) (W : Gaps α g) (q : ℝ) :=
  ∀ i<F.count, (d i).fair (F.data W i) (F.load i W) q

theorem suppression (h : d.Fair F W q) (l : Option ℕ) :
    Nonempty (Lottery.Suppress (fun i => (d i).p) (fun i => (d i).r) F.count q (d.rejects F W l)) := by
  have sup : ∀ i, ∃ f : (d i).A→ℝ, i<F.count →
      (∀ x, (d i).r.prob (d.rejects F W l i x)≤f (x i)) ∧ (d i).p.avg f≤q := by
    intro i
    by_cases e : i<F.count
    · obtain ⟨f,s,w⟩ := h i e
      exact ⟨f,fun _ => ⟨fun _ => s _ _ (below _),w⟩⟩
    exact ⟨fun _ => 1,fun a => (e a).elim⟩
  choose f t using sup
  exact ⟨f,fun i e => (t i e).1,fun i e => (t i e).2⟩

theorem all_fail (p : Clean F.anchor A W) (x : d.First) (y : d.Second)
    (e : ¬ Wins F (d.make x y).R (word A W)) :
    ∀ j∈range F.count, d.rejects F W none j x (y j) := by
  have z : (d.make x y).R.lead F.count (F.data W)=none := by
    cases l : (d.make x y).R.lead F.count (F.data W) with
    | none => rfl
    | some i => exact (e ((Wins.fixed p).mpr ⟨_,l⟩)).elim
  exact fun _ m => (reject x y).mp (no_tests z _ (List.mem_range.mpr (mem_range.mp m)))

theorem first_fail (p : Clean F.anchor A W) (l : i<F.count) (x : d.First) (y : d.Second)
    (e : Leads F (d.make x y).R (word A W) i) :
    ∀ j∈range i, d.rejects F W (some i) j x (y j) := by
  have z := (leads_iff p).mp e
  rw [Contest.lead,split_range l] at z
  have r := ((Passage.wins_iff (by simp) (fun v => (high _ _ _ v).false)).mp z).2
  exact fun _ m => (reject x y).mp (r _ (List.mem_range.mpr (mem_range.mp m)))

theorem miss (h : d.Fair F W q) (p : Clean F.anchor A W) :
    (d.sample F.count).prob (fun z => ¬ Wins F z.R (word A W)) ≤ q^F.count := by
  obtain ⟨r⟩ := suppression h none
  exact r.none le_rfl (P:=fun x y => ¬ Wins F (d.make x y).R (word A W)) (all_fail p)

theorem priority (h : d.Fair F W q) (p : Clean F.anchor A W) (l : i<F.count) (P : Point α g) :
    (d.sample F.count).prob (passes F i P (word A W)) ≤ q^i*(d i).initial (P.scan F i) := by
  obtain ⟨r⟩ := suppression h (some i)
  exact r.chosen l (P:=fun x y => passes F i P (word A W) (d.make x y))
    (fun u v => ((d i).guide u v).launch (P.scan F i))
    (fun x y e => ⟨first_fail p l x y e.2,e.1⟩)

end Pool
end
end Barrier.Lift

