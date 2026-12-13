import Triad.Relative

namespace Triad
open Classical
noncomputable section
variable {α : Type*} {s t M : ℕ}

def arm (T : Board α s M) (v : Site s M × Bool) : α :=
  if v.2 then (T.pair v.1).2 else (T.pair v.1).1

namespace Board
structure Separate (T : Board α s M) : Prop where
  inj : Function.Injective (arm T)
  fixed : ∀ v, arm T v ≠ T.mobile

theorem Separate.owner {B : Board α s M} (h : B.Separate) :
    ∃ O : B.Owners, ∀ m, (∀ v, arm B v ≠ m) → O.atLetter m = none := by
  let f : α → Option (Site s M) := fun x =>
    if e : ∃ v, arm B v = x then some e.choose.1 else none
  have eq (v) : f (arm B v) = some v.1 := by
    have e : ∃ u, arm B u = arm B v := ⟨v,rfl⟩
    simp only [f,dite_eq_left e,h.inj e.choose_spec]
  have ex : ¬∃ v, arm B v = B.mobile := not_exists.mpr h.fixed
  refine ⟨⟨f,by simp only [f,dite_eq_right ex],fun a => eq (a,false),fun a => eq (a,true)⟩,
    ?_⟩
  intro m hm
  simp only [show ¬∃ v, arm B v = m from not_exists.mpr hm, f, dite_false]

structure Scan (s t M : ℕ) where
  index : Block s → Fin t → Fin M
  strict : ∀ b, StrictMono (index b)

namespace Scan
variable (D : Scan s t M)
def slot (a : Site s t) : Site s M := (a.1,D.index a.1 a.2)
theorem inj : Function.Injective D.slot := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  obtain ⟨rfl,eq⟩ := Prod.mk.inj h
  exact Prod.ext rfl ((D.strict a).injective eq)
end Scan

variable (T : Board α s M)
def choose (D : Scan s t M) : Board α s t :=
  ⟨T.mobile,fun a => T.pair (D.slot a)⟩
@[simp] theorem test (D : Scan s t M) (f : α → Tag s) (a : Site s t) :
    (T.choose D).Fit f a ↔ T.Fit f (D.slot a) := Iff.rfl

theorem separate_choose (h : T.Separate) (D : Scan s t M) :
    (T.choose D).Separate := by
  let i : (Site s t × Bool) → (Site s M × Bool) := fun v => (D.slot v.1,v.2)
  have e : Function.Injective i := fun _ _ h =>
    Prod.ext (D.inj (congrArg Prod.fst h)) (congrArg (@Prod.snd (Site s M) Bool) h)
  exact ⟨h.inj.comp e,fun v => h.fixed (i v)⟩

theorem fit_paint (h : T.Separate) (D : Scan s t M) (O : (T.choose D).Owners)
    (off : ∀ m, (∀ v, arm (T.choose D) v ≠ m) → O.atLetter m = none)
    (f : α → Tag s) (P : Path s t) (a : Site s M) :
    T.Fit (O.paint f P) a ↔ T.Fit f a := by
  by_cases e : ∃ b, D.slot b = a
  · obtain ⟨b,rfl⟩ := e
    let u := D.slot b
    let l := b.1.level
    have E (r) (hr : r < l) : O.paint f P (T.pair u).1 r = f (T.pair u).1 r :=
      O.earlier_fixed f P _ _ (O.front b) r hr.ne
    have E' (r) (hr : r < l) : O.paint f P (T.pair u).2 r = f (T.pair u).2 r :=
      O.earlier_fixed f P _ _ (O.rear b) r hr.ne
    rw [← test,← test]
    unfold Fit
    have e1 : key ((T.choose D).front (O.paint f P) b) b.1.level = key ((T.choose D).front f b) b.1.level := key_eq l E
    have e2 : key ((T.choose D).rear (O.paint f P) b) b.1.level = key ((T.choose D).rear f b) b.1.level := key_eq l E'
    rw [e1,e2]
    unfold front rear
    simp only [Owners.paint,O.front,O.rear,up]
    exact and_congr_right fun _ => and_congr_right fun _ => by
      rw [add_right_comm _ _ (1:Color),add_left_inj]
  · have p (j : Bool) : O.atLetter (arm T (a,j)) = none := by
      apply off
      rintro ⟨b,r⟩ z
      exact e ⟨b,congrArg Prod.fst (h.inj (show arm T (D.slot b,r) = _ from z))⟩
    unfold Fit front rear
    rw [O.bare _ _ (T.pair a).1 (p false),O.bare _ _ (T.pair a).2 (p true)]

end Board
end
end Triad
