import Triad.Shares

/-! Assemble all local hypotheses for a single track. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling Assemble
variable {α : Type} {B : ℕ → Type} {i g A b S L D t : ℕ}
  {F : Fleet α B} [Fintype (B i)] {a : List α} {o : α}

theorem minChance_bounds (S : ℕ) : 0<minChance S ∧ minChance S≤1 := delta_bounds _

def rejection (S : ℕ) := 1-minChance S/1536

theorem rejection_bounds (S : ℕ) : 0≤rejection S ∧ rejection S<1 := by
  have q := minChance_bounds S
  unfold rejection
  constructor <;> linarith

theorem supplied (tune : Accuracy S L t D) (fine : 10000000000000000≤D)
    (n : 2≤a.length) (v : o∈a) (m : Census F a i g A b)
    (y : Shares L i g A a.length)
    (room : (3*price S i)^2≤a.length)
    (lab : Gap.Labels (B i)) (u : lab.size=(A:ℤ)) :
    Supply F a o g i (rejection S) (maxFee S) := by
  have j := y.anchors
  obtain ⟨b',H,q⟩ := choose_track tune.start room
  let J : Ticketed S g a.length i t := ⟨b',H,q,by omega,tune.tape,tune.budget⟩
  have l : 1≤lab.size := by rw [u];exact_mod_cast y.positive
  let R := fun τ : B i → Tag J.s => J.press τ lab l
  refine supply (Lottery.all (B i → Tag J.s)) R m.plain v (minChance_bounds S).1.le
    (fun _ => ?_) (fun _ => J.high _ _ _) (fun _ => J.low _ _ _) ?_
  · change ((residents F a i).card:ℤ)≤lab.size
    rw [m.roster,u]
  obtain ⟨r,c⟩ := composition m.size (by omega)
  obtain ⟨μ,w⟩ := iid_exists (ι:=Fin g) (r.cell_finite J.s (a.length+3))
  have z := Ticketed.exception_prob (F:=J) tune fine (y.proportions c) w (y.abundant c)
  refine m.transferred (Q:=fun τ => (R τ).typical) v n c w (J.exception A) z ?_
  exact fun _ _ _ _ h e => Ticketed.typical h e lab u l

end
end Barrier.Lift.Growth

