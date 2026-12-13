import Triad.Mix

/-! A separate exceptional-order estimate for each track suffices.
The construction needs no independence between the tags on
different tracks. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage
variable {α : Type} {β : ℕ→Type} {g k i j : ℕ} {a D : List α} {o : α} {P : Point α g}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {q C : ℝ}
  {d : Pool β g k}

open Assemble SuperpermutationUpperBound

def Deal.ready {X : Type} (d : Deal X g k) (W : Gaps X g) (L : Mask g) (q : ℝ) :=
  d.fair W L q ∧ d.robust W L

def irregular (F : Fleet α β) (d : Pool β g k) (q : ℝ) (i : ℕ) (D : List α) :=
  ∃ A W, D=word A W ∧ Clean F.anchor A W ∧
    ¬(d i).ready (F.data W i) (F.load i W) q

variable {X : Type} {p : Lottery X} {deal : X → Pool β g a.length}

structure PerTrack (F : Fleet α β) (a : List α) (o : α) (q C : ℝ)
    (p : Lottery X) (deal : X → Pool β g a.length) : Prop extends Scale F a o q C where
  root : ∀ t, RootPrice (deal t) F a o C
  fixed : F.anchor o=true
  gaps : (a.filter F.anchor).length=g
  each : ∀ i<F.count, (a.length:ℝ)^9*
    (∑ D∈orders a o, p.prob (fun t => irregular F (deal t) q i D)) ≤ (volume a.length:ℝ)

namespace PerTrack
variable (h : PerTrack F a o q C p deal)
include h
theorem exceptional {D : List α} (e : D∈orders a o) :
    risk p deal F q D≤∑ i∈range F.count, p.prob (fun t => irregular F (deal t) q i D) := by
  obtain ⟨A,W,rfl,t⟩ := decode h.anchor e h.fixed h.gaps
  refine le_trans ?_ (p.union _ (fun i x => irregular F (deal x) q i (word A W)))
  apply p.prob_mono
  intro x b
  by_contra! m
  have u (i : ℕ) (v : i<F.count) : (deal x i).ready (F.data W i) (F.load i W) q := by
    by_contra ne
    exact m i (mem_range.mpr v) ⟨_,_,rfl,t,ne⟩
  exact b ⟨_,_,rfl,t,fun _ a => (u _ a).1,fun _ a => (u _ a).2⟩

theorem cost : (a.length:ℝ)^8*(∑ D∈orders a o, risk p deal F q D) ≤ (volume a.length:ℝ) := by
  have pos : (0:ℝ)<a.length := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) h.size)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun D e => h.exceptional e)
    (by positivity)) ?_
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,←pow_succ',mul_sum]
  refine le_trans (sum_le_card_nsmul _ _ _ (fun _ e => h.each _ (mem_range.mp e))) ?_
  rw [card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.tracks) (by positivity)

theorem samples : Samples q C a :=
  ⟨_,_,F,o,_,_,averaged h.toScale h.root h.cost⟩
end PerTrack

def Provided (a : List α) (q C : ℝ) :=
  ∃ (β : ℕ→Type) (g : ℕ) (F : Fleet α β) (o : α) (X : Type) (p : Lottery X)
    (d : X → Pool β g a.length), PerTrack F a o q C p d

theorem from_tracks
    (h : ∃ (q C : ℝ) (K : ℕ), ∀ {n : ℕ} (a : Word n), a.Nodup → K≤a.length →
      a.length%4=0 → Provided a q C) : Upper := by
  obtain ⟨q,C,K,h⟩ := h
  refine from_lotteries ⟨q,C,K,?_⟩
  intro n a b e l
  obtain ⟨_,_,_,_,_,_,_,p⟩ := h _ b e l
  exact p.samples

end
end Barrier.Lift

