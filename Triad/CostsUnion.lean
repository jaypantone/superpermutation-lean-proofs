import Triad.DepthTests

/-! A union over 3^j events costs at most j ternary digits. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
variable {ι α β γ : Type} {p : Lottery α} {q : Lottery β} {μ : Lottery (ι → α)}
  {S T : Finset ι} {i j : ι} {x y : ι → α}

theorem digit_union (p : Lottery α) (S : Finset ι) (E : ι → α → Prop)
    {j m n : ℕ} (c : S.card≤3^j) (v : j+m≤n)
    (h : ∀ i∈S, p.prob (E i)≤1/3^n) :
    p.prob (fun x => ∃ i∈S, E i x)≤1/3^m := by
  refine (bounded_union p S E h).trans ?_
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have w := Nat.mul_le_mul_right (3^m) c
  rw [←pow_add] at w
  exact_mod_cast w.trans (Nat.pow_le_pow_right (by decide) v)

open Triad Lift Timeline.Job Layout
variable {g s t : ℕ} {U : Type} {P : Plot U g s t} {z : Box} {u : U}
    {v : Lottery (Field g s)} {D m : ℕ}

theorem weak_prob (e : P.limit z.height=m) (T : Finset U)
    (u : ∀ w, P.allowed z w ↔ w∈T) (c : T.card≤3^(12*(2000*m)))
    (h : ∀ w∈T, ∀ x, v.prob (scarce P z w x)≤1/3^(100000050000*m)) :
    v.prob (weak P z)≤1/3^(100000010000*m) := by
  let E (w : U) (x : Tag m) := scarce P z w (spread s x)
  have b (w : U) (a : w∈T) :
      v.prob (fun X => ∃ x∈univ, E w x X)≤1/3^(100000049000*m) := by
    refine digit_union v univ (E w) (j:=m) ?_ (by omega : m+100000049000*m≤100000050000*m)
      (fun _ _ => h _ a _)
    simp only [card_univ,Tag,Color,Fintype.card_fun,Fintype.card_fin,le_refl]
  refine le_trans ?_ (digit_union v T (fun w X => ∃ x∈univ, E w x X) c (by omega) b)
  apply v.prob_mono
  rintro X ⟨w,l,x,p⟩
  have q := crop_scarce p
  rw [e] at q
  exact ⟨_,(u _).mp l,_,mem_univ _,q⟩

def broken (P : Plot U g s t) (b : Wiring.Width) (h : ℕ) (a : Branch) (X : Field g s) :=
  ∃ z∈localBoxes b h a, weak P z X

theorem broken_on (P : Plot U g s t) (b : Wiring.Width) (h : ℕ) (a : Branch) :
    Uses (family P a) (broken P b h a) := by
  intro X Y e
  apply propext
  apply exists_congr
  intro w
  apply and_congr_right
  intro t
  rw [weak_on P w X Y (by rwa [(local_iff.mp t).2.1])]

end
end Barrier.Sampling

