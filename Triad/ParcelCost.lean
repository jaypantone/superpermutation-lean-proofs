import Triad.Parcels

/-! Bound the total cost by a sum over heights. The overestimate
includes all slots at a level, including all the unused ones. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}
variable {m : Width} {l : Site s t} {r : Patch Display s t} {cost : ℕ → ℕ}

def costAt (m : Width) (i h : ℕ) := (i+1)^4*3^(4*m h)

theorem union_bound {α β : Type*} [DecidableEq β] {S : Finset α} {T : α → Finset β}
    (a : ∀ x∈S, (T x).card≤n) : (S.biUnion T).card≤S.card*n :=
  card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ a).trans_eq (smul_eq_mul _ _))

theorem layer_card (a : Sized K c d b) (l : h≤c.H) :
    (layer K c.H b h).card≤(edges K c.H h).card*3^(3*b h) :=
  union_bound (fun _ _ => local_card _ _ _ (a.lower _ l))

theorem per_box (a : Sized K c d b) (l : z.height≤c.H) (u : m z.height≤b z.height)
    (v : t≤3^m z.height) :
    (atBox K c d b m s t z).card≤3^(15*b z.height) := by
  refine le_trans card_image_le ?_
  rw [card_product]
  have p := Nat.pow_le_pow_right (by decide : 0<3) u
  have e : m z.height≤3^b z.height := Nat.le_trans u
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))
  refine le_trans (Nat.mul_le_mul (section_bound a l) ((band_card _ _ _ _).trans
    (Nat.mul_le_mul e (Nat.mul_le_mul p (v.trans p))))) ?_
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem height_cost (a : Sized K c d b) (l : h≤c.H) (u : m h≤b h) (v : t≤3^m h) :
    (atHeight K c d b m s t h).card*costAt m i h≤
      (i+1)^4*((edges K c.H h).card*3^(22*b h)) := by
  have f : ∀ z∈layer K c.H b h, (atBox K c d b m s t z).card≤3^(15*b h) := by
    intro z e
    have r := (local_iff.mp (layer_iff.mp e).2).1
    subst h
    exact per_box a l u v
  unfold atHeight
  have r := (union_bound f).trans (Nat.mul_le_mul_right _ (layer_card a l))
  refine le_trans (Nat.mul_le_mul_right (costAt m i h) r) ?_
  calc
    _ = (i+1)^4*((edges K c.H h).card*(3^(3*b h)*3^(15*b h)*3^(4*m h))) := by
      unfold costAt;ac_rfl
    _ ≤ _ := by
      simp only [←pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem total_cost (a : Sized K c d b) (u : ∀ h, 1≤h → h≤c.H → m h≤b h)
    (v : ∀ h, 1≤h → h≤c.H → t≤3^m h) :
    ∑ r∈parcels K c d b m s t, costAt m i r.1.height≤
      (i+1)^4*(∑ h∈Icc 1 c.H, (edges K c.H h).card*3^(22*b h)) := by
  rw [by_height,mul_sum]
  apply sum_le_sum
  intro h e
  obtain ⟨l,q⟩ := mem_Icc.mp e
  exact height_cost a q (u _ l q) (v _ l q)

end
end Barrier.Lift.Layout

