import Triad.House
import Triad.Batches

/-! The number of distinct prefixes at a height depends only on
the tag digits up through its depth band. -/
namespace Barrier.Lift.Layout
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t n i j k h : ℕ} {R : Manifest Display g s t} {K : Arity} {c : Config}
  {d b : Width} {p : Job} {z : Box} {u : Display}

def crop (n : ℕ) (x : Tag s) : Tag n :=
  fun i => if h : i.val<s then x ⟨i.val,h⟩ else 0

def spread (s : ℕ) (x : Tag n) : Tag s := crop s x

theorem from_crop (x : Tag s) (r : Fin s) (h : r.val<n) : spread s (crop n x) r=x r := by
  simp only [spread,crop,dite_eq_left h,dite_eq_left r.isLt]

theorem restored (l : Block s) (h : l.level.val<n) :
    Triad.key (spread s (crop n l.name)) l.level=l :=
  (Triad.key_eq l.level (fun r e => from_crop _ r (Nat.lt_trans e h))).trans
    (Board.name_id _)

def bandSites (m : Width) (s t : ℕ) (z : Box) :=
  univ.filter (fun l : Site s t => band m z l.1.level.val)

theorem in_band {m : Width} {l : Site s t} :
    l∈bandSites m s t z ↔ band m z l.1.level.val := by simp [bandSites]

theorem band_card (m : Width) (s t : ℕ) (z : Box) :
    (bandSites m s t z).card≤m z.height*(3^m z.height*t) := by
  let n := m z.height
  let f (l : Site s t) := (l.1.level.val,crop n l.1.name,l.2)
  have h : (bandSites m s t z).card≤
      (range n ×ˢ (univ : Finset (Tag n)) ×ˢ (univ : Finset (Fin t))).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro l e
      exact mem_product.mpr ⟨mem_range.mpr (in_band.mp e).2,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
    intro l v k w p
    obtain ⟨u,h,j⟩ := (Prod.mk.inj p).imp_right Prod.mk.inj
    have a := restored l.1 (in_band.mp v).2
    have b := restored k.1 (in_band.mp w).2
    have t : l.1.level=k.1.level := Fin.ext u
    unfold n at h
    rw [h,t] at a
    exact Prod.ext (a.symm.trans b) j
  simpa only [n,card_product,card_range,card_univ,Tag,Color,Fintype.card_fun,Fintype.card_fin] using h

end
end Barrier.Lift.Layout

