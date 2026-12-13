import Triad.ObservedLaw

/-! Each name on the track occurs in the given order, so the
observations also determine the complete sampled tag map. -/
namespace Barrier.Sampling
noncomputable section
open Finset
open scoped Classical
open Triad Lift Assemble
variable {α : Type} {B : ℕ → Type} {g A b s i : ℕ} {a D E : List α} {o : α}
    {F : Fleet α B} [Fintype (B i)] {τ σ : B i → Tag s} {X : Field g s}

structure Census (F : Fleet α B) (a : List α) (i g A b : ℕ) [Fintype (B i)] : Prop where
  plain : a.Nodup
  anchors : (a.filter F.anchor).length=g
  letters : (a.filter (F.belongs i)).length=A
  outside : (a.filter (other F.anchor (F.belongs i))).length=b
  names : Fintype.card (B i)=A

namespace Census
variable (m : Census F a i g A b)
include m

theorem size : g+A+b=a.length := by
  rw [←m.anchors,←m.letters,←m.outside]
  exact sizes (F.away i) a

theorem roster : (residents F a i).card=A :=
  (List.toFinset_card_of_nodup (m.plain.filter _)).trans m.letters

theorem all_names (p : D.Perm a) (x : B i) : ∃ y∈D, F.belongs i y=true ∧ F.name i y=x := by
  have h : (residents F a i).image (F.name i)=univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn,m.roster,m.names]
    exact fun _ u _ v => F.name_eq (members u).2 (members v).2
  have u := mem_univ x
  rw [←h] at u
  obtain ⟨y,t,e⟩ := mem_image.mp u
  exact ⟨y,p.mem_iff.mpr (members t).1,(members t).2,e⟩

theorem wide : Fintype.card (B i → Tag s)=(3^s)^A := by
  simp only [Tag,Color,Fintype.card_fun,m.names,Fintype.card_fin]

theorem untag (p : D.Perm a)
    (e : D.map (symbol F.anchor (F.belongs i) (τ ∘ F.name i))=
      D.map (symbol F.anchor (F.belongs i) (σ ∘ F.name i))) : τ=σ := by
  funext x
  obtain ⟨y,u,t,rfl⟩ := m.all_names p x
  exact tags_equal (x:=y) (τ:=τ ∘ F.name i) (σ:=σ ∘ F.name i) e u (F.away _ _ t) t

end Census

abbrev Pairing (α : Type) (β : Type) (s : ℕ) := List α × (β → Tag s)
def relation (F : Fleet α B) (i : ℕ) (w : Pairing α (B i) s) (X : Field g s) :=
  w.1.map (symbol F.anchor (F.belongs i) (w.2 ∘ F.name i))=flatten X

theorem Census.recover_pair (m : Census F a i g A b) {w v : Pairing α (B i) s}
    (p : w.1.Perm a)
    (q : records F.anchor (F.belongs i) w.1=records F.anchor (F.belongs i) v.1)
    (x : relation F i w X) (y : relation F i v X) : w=v := by
  obtain ⟨D,τ⟩ := w
  obtain ⟨E,σ⟩ := v
  have e := Eq.trans x (Eq.symm y)
  have d : D=E := recover e q
  subst E
  exact Prod.ext rfl (m.untag p e)

end
end Barrier.Sampling

