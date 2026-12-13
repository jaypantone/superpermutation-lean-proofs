import Triad.ConditionalCost

/-! Forget the labels within each of the three categories. In the
remaining sequence, distinguish stop, outside and tagged resident. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift
variable {α β : Type} {s t g A b n : ℕ} {G I : α → Bool} {x y : α} {D E a : List α}
  {τ σ : α → β} {M : Plan α g} {W : Gaps α g}

def other (G I : α → Bool) (x : α) := !G x && !I x
def item (I : α → Bool) (τ : α → β) (x : α) := if I x then some (τ x) else none
def symbol (G I : α → Bool) (τ : α → β) (x : α) :=
  if G x then none else some (item I τ x)
def records (G I : α → Bool) (D : List α) :=
  (D.filter G,D.filter I,D.filter (other G I))

theorem recover_head (q : symbol G I τ x=symbol G I σ y)
    (m : records G I (x::D)=records G I (y::E)) : x=y := by
  simp only [records,Prod.mk.injEq] at m
  cases h : G x <;> cases l : G y <;> cases u : I x <;> cases v : I y <;>
    simp [symbol,item,other,h,l,u,v] at q m <;> first | exact m.1.1 | exact m.2.1.1 | exact m.2.2.1

theorem recover_tail (m : records G I (x::D)=records G I (x::E)) :
    records G I D=records G I E := by
  have t (p : α → Bool) (e : (x::D).filter p=(x::E).filter p) : D.filter p=E.filter p := by
    cases h : p x <;> simpa [h] using e
  simp only [records,Prod.mk.injEq] at m ⊢
  exact ⟨t _ m.1,t _ m.2.1,t _ m.2.2⟩

theorem recover (q : D.map (symbol G I τ)=E.map (symbol G I σ))
    (m : records G I D=records G I E) : D=E := by
  induction D generalizing E with
  | nil => simpa using q
  | cons x D ih =>
    cases E with
    | nil => simp at q
    | cons y E =>
      obtain ⟨w,e⟩ := List.cons.inj q
      obtain rfl := recover_head w m
      rw [ih e (recover_tail m)]

theorem tags_equal (q : D.map (symbol G I τ)=D.map (symbol G I σ))
    (m : x∈D) (u : G x=false) (v : I x=true) : τ x=σ x := by
  have h := List.map_inj_left.mp q x m
  simpa [symbol,u,item,v] using h

def bins (G I : α → Bool) (a : List α) :=
  (a.filter G).permutations.toFinset ×ˢ
  (a.filter I).permutations.toFinset ×ˢ
  (a.filter (other G I)).permutations.toFinset

theorem binned (G I : α → Bool) (q : D.Perm a) : records G I D∈bins G I a := by
  simp only [records,bins,mem_product,List.mem_toFinset,List.mem_permutations]
  exact ⟨q.filter _,q.filter _,q.filter _⟩

theorem bins_card (h : a.Nodup) (u : (a.filter G).length=g)
    (v : (a.filter I).length=A) (w : (a.filter (other G I)).length=b) :
    (bins G I a).card=orderings g A b := by
  have z (Q : α → Bool) : (a.filter Q).permutations.toFinset.card=(a.filter Q).length.factorial :=
    (List.toFinset_card_of_nodup (List.nodup_permutations _ (h.filter Q))).trans
      (List.length_permutations _)
  rw [bins,card_product,card_product,z,z,z,u,v,w,orderings,mul_assoc]

theorem sizes (h : ∀ x, I x=true → G x=false) (a : List α) :
    (a.filter G).length+(a.filter I).length+(a.filter (other G I)).length=a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases e : I x
    · cases v : G x <;> simp [other,e,v] at * <;> omega
    have v := h _ e
    simp [other,e,v] at *
    omega

end
end Barrier.Sampling

