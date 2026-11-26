import Round4.SectionOne

namespace Round4.Catalogue
open Finset
attribute [local instance 10] Classical.propDecidable

/-- Reindex uniform whole-grid draws into the current coordinate,
coordinates of the named neighbours, and the remaining coordinates.
The returned projection reads those same coordinates of the global draw. -/
theorem independent_coordinates {B J Θ : Type} [Fintype B] [Fintype J] [Fintype Θ]
    (a : B) (inc : J ↪ B) (away : ∀ j, inc j≠a) :
    ∃ (O : Type) (_ : Fintype O) (e : (B → Θ) ≃ Θ × (J → Θ) × O),
      ∀ draw, (e draw).1=draw a ∧ ∀ j, (e draw).2.1 j=draw (inc j) := by
  classical
  let rest := {b : B // b≠a}
  let named : J ↪ rest := ⟨fun j => ⟨inc j,away j⟩,fun _ _ eq => inc.injective (congrArg Subtype.val eq)⟩
  let N := Set.range named
  let restIndex : J ⊕ (Nᶜ : Set rest) ≃ rest :=
    (Equiv.sumCongr (Equiv.ofInjective named named.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl N)
  let restrict := (Equiv.arrowCongr restIndex.symm (Equiv.refl Θ)).trans (Equiv.sumArrowEquivProdArrow ..)
  let e := (Equiv.funSplitAt a Θ).trans (Equiv.prodCongr (Equiv.refl Θ) restrict)
  exact ⟨(Nᶜ : Set rest) → Θ,inferInstance,e,fun _ => ⟨rfl,fun _ => rfl⟩⟩

/-- Average the actual number of available backgrounds for the selected
shapes of one line. The catalogue draw for that line is common across
all its backgrounds. Other lines may have different good subsets. -/
theorem selected_background_average {U V Θ O X G : Type} [Fintype U] [Fintype V] [Fintype Θ]
    [Fintype O] [Fintype G] [DecidableEq X] (coordinates : G ≃ Θ × V × O)
    (raw : Finset X) (cat : Θ → Finset X) (stock : ∀ θ, cat θ⊆raw) (r : Nat)
    (size : raw.card*Fintype.card Θ≤87*r^2*∑ θ, (cat θ).card)
    (good : X → U × V → Prop)
    (half : ∀ q∈raw, Fintype.card (U×V)≤2*(univ.filter (good q)).card) :
    let inventory (draw : G) := ∑ q∈cat (coordinates draw).1,
      (univ.filter (fun w : U => good q (w,(coordinates draw).2.1))).card
    raw.card*Fintype.card U*Fintype.card G≤174*r^2*∑ draw, inventory draw := by
  classical
  intro inventory
  let num (q : X) (v : V) := (univ.filter (fun u : U => good q (u,v))).card
  have each (q) (hq : q∈raw) : Fintype.card U*Fintype.card V≤2*∑ v, num q v := by
    have val : (univ.filter (good q)).card=∑ v, num q v := by simp only [num,card_filter,Fintype.sum_prod_type]; rw [sum_comm]
    simpa only [Fintype.card_prod,val] using half q hq
  have perDraw (θ) : (cat θ).card*(Fintype.card U*Fintype.card V)≤2*∑ v, ∑ q∈cat θ, num q v := calc
    _ = ∑ _q∈cat θ, (Fintype.card U*Fintype.card V) := by simp
    _ ≤ ∑ q∈cat θ, 2*∑ v, num q v := sum_le_sum (fun q hq => each q (stock θ hq))
    _ = _ := by rw [← mul_sum,sum_comm]
  let total := ∑ θ, ∑ v, ∑ q∈cat θ, num q v
  have counted : ∑ draw, inventory draw=total*Fintype.card O := by
    rw [← coordinates.symm.sum_comp inventory]
    simp only [inventory,Equiv.apply_symm_apply,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]
    dsimp [total,num]; rw [mul_comm]; simp_rw [mul_sum]
  have times : (∑ θ, (cat θ).card)*(Fintype.card U*Fintype.card V)≤2*total := by
    rw [sum_mul,mul_sum]; exact sum_le_sum (fun θ _ => perDraw θ)
  have branch := Nat.mul_le_mul_left (87*r^2) times
  have grand := Nat.mul_le_mul_right (Fintype.card U*Fintype.card V) size
  have base : (raw.card*Fintype.card Θ)*(Fintype.card U*Fintype.card V)≤174*r^2*total := by
    apply grand.trans; convert branch using 1 <;> ring
  have same := Fintype.card_congr coordinates
  rw [Fintype.card_prod,Fintype.card_prod] at same
  rw [same,counted]; convert Nat.mul_le_mul_right (Fintype.card O) base using 1 <;> ring

/-- Summing the line inventories fixes one common draw for the whole
grid. The maximizing draw is shared across every old-order background. -/
theorem choose_global_draw {B G : Type} [Fintype B] [Fintype G] [Nonempty G]
    (inventory : B → G → Nat) (supply cost : Nat)
    (each : ∀ b, supply*Fintype.card G≤cost*∑ g, inventory b g) :
    ∃ g, Fintype.card B*supply≤cost*∑ b, inventory b g := by
  classical
  have all := sum_le_sum (s := (univ : Finset B)) (fun b _ => each b)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_comm] at all
  by_contra! failed
  have strict := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset G).Nonempty) (fun g _ => failed g)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at strict
  change Fintype.card B*(supply*Fintype.card G)≤_ at all
  change _<Fintype.card G*(Fintype.card B*supply) at strict
  exact strict.not_ge (by convert all using 1 <;> ring)

end Round4.Catalogue

