import Triad.LocalSupply

/-! Choose the tags one track at a time, then use independence
only for the residues and other display constants. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Gap Assemble
variable {α : Type} {β : ℕ→Type} {a D : List α} {o : α} {g k i : ℕ}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {δ q C : ℝ}

def offTrack (F : Fleet α β) (i : ℕ) (P : Gaps (β i) g → Mask g → Prop) (D : List α) :=
  ∃ A W, D=word A W ∧ Clean F.anchor A W ∧ ¬ P (F.data W i) (F.load i W)

def Supply (F : Fleet α β) (a : List α) (o : α) (g i : ℕ) (q C : ℝ) :=
  ∃ d : Deal (β i) g a.length,
    (∀ s, (a.length:ℝ)*(residents F a i).card*d.initial s≤C*((i:ℝ)+1)^4) ∧
    (a.length:ℝ)^9*(∑ D∈orders a o, flag (offTrack F i (fun W m => d.ready W m q) D))
      ≤(volume a.length:ℝ)

theorem supply {X V Z : Type} (p : Lottery X) (B : X → Press (β i) g a.length Z V)
    (n : a.Nodup) (e : o∈a) (l : 0≤δ)
    (u : ∀ x, (residents F a i).card≤(B x).edition.rule.lab.size)
    (w : ∀ x, (B x).high (C*((i:ℝ)+1)^4)) (z : ∀ x, (B x).low δ)
    (h : (a.length:ℝ)^9*
      (∑ D∈orders a o, p.prob (fun x => offTrack F i (B x).typical D))≤(volume a.length:ℝ)) :
    Supply F a o g i (1-δ/1536) C := by
  obtain ⟨x,t⟩ := p.choice (fun x => ∑ D∈orders a o, flag (offTrack F i (B x).typical D))
  rw [p.sum (orders a o) (fun D x => flag (offTrack F i (B x).typical D))] at t
  refine ⟨(B x).deal,(B x).start (w x) (u x),le_trans ?_ h⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ t
  refine sum_le_sum fun D r => flag_mono ?_
  rintro ⟨A,W,rfl,c,b⟩
  have t := ((mem_orders e).mp r).2.nodup_iff.mpr n
  exact ⟨_,_,rfl,c,fun s => b ((B x).ready s (z x) l (F.simple t i) (F.unique t i))⟩

theorem all_supplied (h : Scale F a o q C) (u : F.anchor o=true)
    (l : (a.filter F.anchor).length=g)
    (base : ∀ i, Nonempty (Deal (β i) g a.length))
    (r : ∀ i<F.count, Supply F a o g i q C) : Provided a q C := by
  let d : Pool β g a.length := fun i =>
    if t : i<F.count then (r i t).choose else Classical.choice (base i)
  refine ⟨_,g,F,o,Unit,Lottery.pure (),fun _ => d,h,?_,u,l,?_⟩
  · intro _ i t P _
    dsimp only [d]
    rw [dite_eq_left t]
    exact (r i t).choose_spec.1 _
  intro i t
  have eq (D) : irregular F d q i D=offTrack F i (fun W m => (r i t).choose.ready W m q) D := by
    simp only [irregular,d,dite_eq_left t,offTrack]
  simp only [Lottery.prob,Lottery.pure,eq]
  exact (r i t).choose_spec.2

end
end Barrier.Lift

