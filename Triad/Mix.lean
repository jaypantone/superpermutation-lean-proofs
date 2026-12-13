import Triad.TypicalOrder

/-! Integrate over the tags last. On atypical orders we use just
the trivial probability bound of one. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage
variable {α : Type} {β : ℕ→Type} {g k i j : ℕ} {a D : List α} {o : α} {P : Point α g}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {q C : ℝ}
  {d : Pool β g k}

def mix {X : Type} (p : Lottery X) (d : X → Pool β g k) (n : ℕ) :=
  p.bind fun t => (d t).sample n

def risk {X : Type} (p : Lottery X) (d : X → Pool β g k) (F : Fleet α β) (q : ℝ) (D : List α) :=
  p.prob fun t => ¬ (d t).Typical F D q

open Assemble
structure Scale (F : Fleet α β) (a : List α) (o : α) (q C : ℝ) : Prop where
  distinct : a.Nodup
  anchor : o∈a
  size : 2≤a.length
  tracks : F.count≤a.length
  inhabited : ∀ i<F.count, 0<(residents F a i).card
  decay : 0≤q ∧ q<1
  rate : (a.length:ℝ)^8*q^F.count≤1
  positive : 0≤C

def RootPrice (d : Pool β g a.length) (F : Fleet α β) (a : List α) (o : α) (C : ℝ) :=
  ∀ i<F.count, ∀ P∈station F a o i g,
    (a.length:ℝ)*(residents F a i).card*(d i).initial (P.scan F i)≤C*((i:ℝ)+1)^4

variable {X : Type} {p : Lottery X} {deal : X → Pool β g a.length}

theorem integrate {b z : ℝ} (p : Lottery X) (d : X → Pool β g k)
    (F : Fleet α β) (D : List α) (q : ℝ) (P : Design β g k → Prop)
    (l : 0≤b) (m : 0≤z)
    (h : ∀ t, (d t).Typical F D q → b*((d t).sample F.count).prob P≤z) :
    b*(mix p d F.count).prob P≤z+b*risk p d F q D := by
  let f (t : X) := ((d t).sample F.count).prob P
  let v (t : X) := flag (¬ (d t).Typical F D q)
  have r (t : X) : b*f t≤z+b*v t := by
    by_cases e : (d t).Typical F D q
    · simp [v,e,flag,f];exact h _ e
    simp [v,e,flag]
    exact (mul_le_of_le_one_right l (((d t).sample _).prob_le P)).trans (le_add_of_nonneg_left m)
  have k := p.mono r
  rw [p.mul,p.add,p.const,p.mul] at k
  exact k

theorem averaged (h : Scale F a o q C) (u : ∀ t, RootPrice (deal t) F a o C)
    (b : (a.length:ℝ)^8*(∑ D∈orders a o, risk p deal F q D)≤(volume a.length:ℝ)) :
    Odds F a o (mix p deal F.count) q C (risk p deal F q) := by
  have t := h.decay.1
  have y := h.positive
  refine ⟨h.distinct,h.anchor,h.size,h.tracks,h.inhabited,h.decay,h.rate,h.positive,
    fun _ _ => p.prob_pos _,b,?_,?_,?_⟩
  · intro D _
    simpa only [one_mul] using integrate (b:=1) p deal F D q (fun z => ¬ Wins F z.R D)
      zero_le_one (by positivity : 0≤q^F.count)
      (fun _ s => by rw [one_mul];exact s.miss)
  · intro D _
    simpa only [one_mul,zero_add] using integrate p deal F D q (fun z => Fault F a o z.B D)
      zero_le_one le_rfl (fun _ s => by rw [s.blocked,one_mul])
  intro i e P m j _
  apply integrate _ _ _ _ _ _ (by positivity) (by positivity)
  intro x s
  apply le_trans (mul_le_mul_of_nonneg_left (s.priority e P) (by positivity))
  have r := mul_le_mul_of_nonneg_right (u x _ e _ m) (by positivity : 0≤q^i)
  linarith only [r]

end
end Barrier.Lift

