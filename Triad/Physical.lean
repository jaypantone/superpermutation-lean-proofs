import Triad.Pairs
import Triad.Power

namespace Triad
noncomputable section
variable {s t : ℕ} {α : Type*}
variable {x y : Tag s} {l : Fin s} {a : Site s t}

def coord (a : Site s t) : Slot s t := (a.1.level,a.2)

@[simp] theorem coord_at (x : Tag s) (i : Slot s t) :
    coord (atSlot x i) = i := rfl

theorem site_eq (e : key x a.1.level = a.1) :
    atSlot x (coord a) = a := Prod.ext e rfl

theorem same_key_earlier (e : key x l = key y l) (r : Fin s) (h : r < l) : x r = y r := by
  have u := congrArg (fun p => p.name r) e
  simpa [key,h] using u

namespace Board
variable (tag : α → Tag s) (B : Board α s t)

def emits (a : Site s t) : Prop :=
  key (tag B.mobile) a.1.level = a.1 ∧ Forward (B.path tag) (tag B.mobile) (coord a)

def receives (a : Site s t) : Prop :=
  key (tag B.mobile) a.1.level = a.1 ∧ Back (B.path tag) (tag B.mobile) (coord a)

variable {tag B}

theorem jump_of_spin (e : B.Ready tag) (f : (B.spin a).Ready tag) :
    Jump (B.path tag) (tag B.mobile) ((B.spin a).path tag)
      (tag (B.spin a).mobile) (coord a) := by
  obtain ⟨kx,fx,fy,u⟩ := preconditions e f
  have ky : key (tag (B.spin a).mobile) a.1.level = a.1 := (e a).1
  have past := same_key_earlier (kx.trans ky.symm)
  refine ⟨?_,fx.symm ▸ fy,?_,?_,?_⟩
  · intro r hr
    change r < a.1.level at hr
    refine ⟨?_,past r hr⟩
    funext j
    have k : key (tag B.mobile) r = key (tag (B.spin a).mobile) r :=
      key_eq _ fun l hl => past _ (hl.trans hr)
    have d : (key (tag (B.spin a).mobile) r,j) ≠ a := by
      intro he
      exact hr.ne (congrArg (fun z : Site s t => z.1.level) he)
    unfold path digit front
    rw [k,B.same a _ d]
  · change B.digit tag (atSlot (tag B.mobile) (coord a)) = _
    rw [site_eq kx]
    exact fx.symm
  · change (B.spin a).digit tag (atSlot (tag (B.spin a).mobile) (coord a)) = _
    rw [site_eq ky,u,← fx]
    rfl
  · intro j h
    change j ≠ a.2 at h
    change B.digit tag (key (tag B.mobile) a.1.level,j) =
      (B.spin a).digit tag (key (tag (B.spin a).mobile) a.1.level,j)
    rw [kx,ky]
    have ne : (a.1,j) ≠ a := fun q => h (congrArg Prod.snd q)
    unfold digit front
    rw [B.same _ _ ne]

theorem emits_unique {b : Site s t} (u : B.emits tag a) (v : B.emits tag b) : a=b := by
  exact (site_eq u.1).symm.trans ((congrArg _ (u.2.unique v.2)).trans (site_eq v.1))

theorem receives_unique {b : Site s t} (u : B.receives tag a) (v : B.receives tag b) : a=b := by
  exact (site_eq u.1).symm.trans ((congrArg _ (u.2.unique v.2)).trans (site_eq v.1))

theorem emits_spin (e : B.Ready tag) (a : Site s t) :
    B.emits tag a ↔ (B.spin a).Ready tag ∧ (B.spin a).receives tag a := by
  constructor
  · intro h
    have z := h.2.2.color
    change B.digit tag (atSlot (tag B.mobile) (coord a)) = _ at z
    rw [site_eq h.1] at z
    have r := ready_spin e h.1 z.symm
    exact ⟨r,(e a).1,(jump_of_spin e r).chosen.mp h.2⟩
  · rintro ⟨r,h⟩
    exact ⟨(preconditions e r).1,(jump_of_spin e r).chosen.mpr h.2⟩

theorem receives_unspin (e : B.Ready tag) (a : Site s t) :
    B.receives tag a ↔ (B.unspin a).Ready tag ∧ (B.unspin a).emits tag a := by
  constructor
  · intro h
    have z := h.2.2.color
    change B.digit tag (atSlot (tag B.mobile) (coord a)) = _ at z
    rw [site_eq h.1] at z
    have r := ready_unspin e h.1 z.symm
    refine ⟨r,(emits_spin r a).mpr ?_⟩
    rw [unspin_spin]
    exact ⟨e,h⟩
  · rintro ⟨r,h⟩
    have w := (emits_spin r a).mp h
    rw [unspin_spin] at w
    exact w.2

theorem ordered (e : B.Ready tag) (f : (B.spin a).Ready tag) {b : Site s t}
    (h : (B.spin a).receives tag b) (lt : Earlier (coord b) (coord a)) :
    ∃ c, B.emits tag c ∧ Earlier (coord c) (coord a) := by
  obtain ⟨k,z,u⟩ := (jump_of_spin e f).no_block h.2 lt
  exact ⟨atSlot (tag B.mobile) k,⟨rfl,z⟩,u⟩

theorem blocked : B.path tag ∈ dead (tag B.mobile) t ↔ ¬ ∃ a, B.emits tag a := by
  rw [dead_iff]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨i,h⟩
    exact ⟨atSlot (tag B.mobile) i,rfl,h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,h.2⟩

theorem blocked_reverse :
    B.path tag ∈ dead (tag B.mobile) t ↔ ¬ ∃ a, B.receives tag a := by
  rw [dead_reverse]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨i,h⟩
    exact ⟨atSlot (tag B.mobile) i,rfl,h⟩
  · rintro ⟨a,h⟩
    exact ⟨_,h.2⟩

end Board
end
end Triad
