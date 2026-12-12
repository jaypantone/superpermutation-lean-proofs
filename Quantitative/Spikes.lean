import Quantitative.RobustMatching
import Quantitative.FiniteRoles

/-! Two source slots suffice for distinguishing stationary rows. At most
one of the two labels can be mobile on the other side. -/
namespace CoefficientTwoPrecision.RobustMatching
open FiniteRoles

variable {M : Nat} {A B : Type}

def Pin (q : A → ZMod M) (a : A) : Prop :=
  ∀ i j b, a ≠ b → ∀ e : ℤ, -4 ≤ e → e ≤ 4 →
    q a - q i = q b - q j + (e : ZMod M) → a=i ∧ b=j

structure Wide (q : A → ZMod M) : Prop where
  separate : ∀ i j, ∀ e : ℤ, -4 ≤ e → e ≤ 4 →
    q i - q j = (e : ZMod M) → i=j
  pins : ∃ a b, a ≠ b ∧ Pin q a ∧ Pin q b

theorem wide_injective (q : A → ZMod M) (h : Wide q) : Function.Injective q := by
  intro i j ij
  exact h.separate i j 0 (by decide) (by decide) (by simp [ij])

theorem wide_reindex (f : A ≃ B) (q : B → ZMod M) (h : Wide q) :
    Wide (q ∘ f) := by
  refine ⟨fun i j e lo hi eq => f.injective (h.separate _ _ e lo hi eq),?_⟩
  have lift (a : B) (ha : Pin q a) : Pin (q ∘ f) (f.symm a) := by
    intro i j b ab e lo hi eq
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at eq
    have ne : a ≠ f b := by
      rintro rfl
      exact ab (f.symm_apply_apply b)
    have z := ha (f i) (f j) (f b) ne e lo hi eq
    exact ⟨by rw [z.1,f.symm_apply_apply], f.injective z.2⟩
  obtain ⟨a,b,d,x,y⟩ := h.pins
  exact ⟨_,_,f.symm.injective.ne d,lift a x,lift b y⟩

theorem wide_zero [DecidableEq A] {q : A → ZMod M} (h : Wide q)
    (i j : A) (e : ℤ) (lo : -4 ≤ e) (hi : e ≤ 4)
    (eq : difference q (pairIndex i j) = difference q none + (e : ZMod M)) :
    pairIndex i j = none := by
  rw [difference_pairIndex] at eq
  have ne := h.separate i j e lo hi (by simpa [difference] using eq)
  simp [pairIndex,ne]

theorem pin_matches {k : Nat} {Control : Type} (hk : 3 ≤ k)
    (q : Fin k → ZMod M) (wide : Wide q)
    (first second : Role k ≃ Control) (t t' : ZMod M) (p p' : Fin k → Bool)
    (eq : ∀ i j, Matches first second i j →
      q i + t + (bit (p i) : ZMod M) = q j + t' + (bit (p' j) : ZMod M)) :
    ∀ i j, Matches first second i j → i=j := by
  obtain ⟨a,b,ne,pa,pb⟩ := wide.pins
  obtain ⟨x,y,px,m⟩ : ∃ x y, Pin q x ∧ Matches first second x y := by
    by_cases h : ∃ y, Matches first second a y
    · obtain ⟨y,w⟩ := h; exact ⟨a,y,pa,w⟩
    by_cases g : ∃ y, Matches first second b y
    · obtain ⟨y,w⟩ := g; exact ⟨b,y,pb,w⟩
    exact (ne (Option.some.inj (first.injective
      ((unmatched_is_mobile first second a h).trans
        (unmatched_is_mobile first second b g).symm)))).elim
  have pair (u v : Fin k) (f : Matches first second u v) (nx : x ≠ u) :
      x=y ∧ u=v := by
    let e := bit (p' y) - bit (p x) - (bit (p' v) - bit (p u))
    have bound (j : Bool) : 0 ≤ bit j ∧ bit j ≤ 1 := by cases j <;> decide
    have le := bound (p' y); have le' := bound (p x)
    have lu := bound (p u); have lv := bound (p' v)
    apply px y v u nx e (by dsimp [e]; omega) (by dsimp [e]; omega)
    rw [equal_cuts_difference q t t' x y _ _ (eq x y m),
        equal_cuts_difference q t t' u v _ _ (eq u v f)]
    simp only [e,Int.cast_sub]
    ring
  intro i j ij
  by_cases h : x=i
  · subst i
    have same := matches_target_unique first second x y j m ij
    obtain ⟨u,v,l,s,d,f,g⟩ := two_matches hk first second
    by_cases xu : x=u
    · exact (pair l s g (by rwa [xu])).1.trans same
    · exact (pair u v f xu).1.trans same
  exact (pair i j ij h).2
end CoefficientTwoPrecision.RobustMatching
