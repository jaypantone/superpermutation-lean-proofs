import Triad.PoolPriority

/-! A full order can be used for all tracks at once. Robustness
checks only the effect of changing a single gap. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Tracks Gap Passage
variable {α : Type} {β : ℕ→Type} {g k i j : ℕ} {a D : List α} {o : α} {P : Point α g}
  {F : Fleet α β} {A : Plan α g} {W : Gaps α g} {q C : ℝ}
  {d : Pool β g k}

def Deal.robust {X : Type} (d : Deal X g k) (W : Gaps X g) (L : Mask g) :=
  ∀ u v (s : Local X g) l, (∀ j, j≠l → s.W j=W j) → ¬ (d.guide u v).blocked s L

namespace Pool

def Typical (d : Pool β g k) (F : Fleet α β) (D : List α) (q : ℝ) :=
  ∃ A W, D=word A W ∧ Clean F.anchor A W ∧ d.Fair F W q ∧
    ∀ i<F.count, (d i).robust (F.data W i) (F.load i W)

theorem Typical.safe (h : d.Typical F D q) (a : List α) (o : α) (x : d.First) (y : d.Second) :
    ¬Fault F a o (d.make x y).B D := by
  obtain ⟨A,W,rfl,z,_,r⟩ := h
  intro f
  obtain ⟨i,l,P,_,t,j,V,e,m,b,u⟩ := f.single
  obtain ⟨_,rfl⟩ := z.unique m e
  have c : F.load i W=F.load i P.W := by
    funext a
    unfold Fleet.load total
    apply sum_congr rfl
    intro k w
    rw [Policy.occupancy,Policy.occupancy,u _ (mem_erase.mp w).1]
  refine r i l (x i) (y i) (P.scan F i) j ?_ ?_
  · intro s ne
    simp [Point.scan,Fleet.data,project,b s ne]
  rw [c]
  exact t

theorem Typical.miss (h : d.Typical F D q) :
    (d.sample F.count).prob (fun z => ¬ Wins F z.R D) ≤ q^F.count := by
  obtain ⟨_,_,rfl,z,f,_⟩ := h
  exact Pool.miss f z

theorem Typical.priority (h : d.Typical F D q) (l : i<F.count) (P : Point α g) :
    (d.sample F.count).prob (passes F i P D) ≤ q^i*(d i).initial (P.scan F i) := by
  obtain ⟨_,_,rfl,z,f,_⟩ := h
  exact Pool.priority f z l P

theorem Typical.blocked (h : d.Typical F D q) (a : List α) (o : α) :
    (d.sample F.count).prob (fun z => Fault F a o z.B D)=0 := by
  change (Lottery.draws (fun i => (d i).p) F.count).avg (fun x =>
    (Lottery.draws (fun i => (d i).r) F.count).avg
      (fun y => flag (Fault F a o (d.make x y).B D)))=0
  simp only [flag,ite_eq_right (h.safe a o _ _),Lottery.const]

end Pool
end
end Barrier.Lift

