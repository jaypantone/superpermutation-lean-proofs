import Triad.Physical

/-! The matched and skipped depths in one physical section. The two
directions are interchanged after reflecting the three colors. -/
namespace Barrier
open Triad
noncomputable section

def opp (c : Color) : Color := 0-c

@[simp] theorem opp_opp (c : Color) : opp (opp c) = c := by decide +revert

theorem reflected (c : Color) : opp c = up (opp (up c)) := by decide +revert

def invTag {s : ℕ} (x : Tag s) : Tag s := fun l => opp (x l)
def flipTape {t : ℕ} (w : Tape t) : Tape t := fun j => opp (w j)
def invPath {s t : ℕ} (w : Path s t) : Path s t := fun l => flipTape (w l)

variable {s t : ℕ} {x y : Tag s} {w v : Path s t} {i j : Slot s t}

theorem reflect_jump (e : Jump w x v y i) :
    Jump (invPath v) (invTag y) (invPath w) (invTag x) i := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro l lt
    obtain ⟨p,d⟩ := e.past _ lt
    simp only [invPath,invTag,p,d,and_self]
  · simp only [invTag,e.digit]
    exact reflected _
  · simp only [invTag,invPath,flipTape,e.digit,e.edge.2.1]
  · simp only [invTag,invPath,flipTape,e.digit,e.edge.1]
    exact reflected _
  · intro k ne
    simp only [invPath,flipTape,e.edge.2.2 _ ne]

abbrev Mask (s : ℕ) := Fin s → Prop

def active (w : Path s t) (x : Tag s) (l : Fin s) :=
  ∃ k, Left (invPath w l) (invTag x l) k

theorem active_iff {l : Fin s} :
    active w x l ↔ ∃ k, Right (invPath w l) (invTag x l) k :=
  left_exists.trans right_exists.symm

def prior (M : Mask s) (w : Path s t) (x : Tag s) (l : Fin s) :=
  ∀ r, r < l → M r → ¬ active w x r

def outgoing (M : Mask s) (w : Path s t) (x : Tag s) (i : Slot s t) :=
  prior M w x i.1 ∧ M i.1 ∧ Right (invPath w i.1) (invTag x i.1) i.2

def incoming (M : Mask s) (w : Path s t) (x : Tag s) (i : Slot s t) :=
  prior M w x i.1 ∧ M i.1 ∧ Left (invPath w i.1) (invTag x i.1) i.2

variable {M N : Mask s}

theorem same_domain :
    (∃ k, outgoing M w x k) ↔ ∃ k, incoming M w x k := by
  constructor
  · rintro ⟨k,p,m,a⟩
    obtain ⟨l,u⟩ := active_iff.mpr ⟨_,a⟩
    exact ⟨(k.1,l),p,m,u⟩
  · rintro ⟨k,p,m,a⟩
    obtain ⟨l,u⟩ := active_iff.mp ⟨_,a⟩
    exact ⟨(k.1,l),p,m,u⟩

theorem outgoing.unique (a : outgoing M w x i) (b : outgoing M w x j) : i=j := by
  have h : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with l|l|l
    · exact (b.1 _ l a.2.1 (active_iff.mpr ⟨_,a.2.2⟩)).elim
    · exact l
    · exact (a.1 _ l b.2.1 (active_iff.mpr ⟨_,b.2.2⟩)).elim
  have c := a.2.2
  rw [h] at c
  exact Prod.ext h (c.unique b.2.2)

theorem incoming.unique (a : incoming M w x i) (b : incoming M w x j) : i=j := by
  have h : i.1 = j.1 := by
    rcases lt_trichotomy i.1 j.1 with l|l|l
    · exact (b.1 _ l a.2.1 ⟨_,a.2.2⟩).elim
    · exact l
    · exact (a.1 _ l b.2.1 ⟨_,b.2.2⟩).elim
  have c := a.2.2
  rw [h] at c
  exact Prod.ext h (c.unique b.2.2)

theorem prior_iff (e : Jump w x v y i) (mask : ∀ l, l ≤ i.1 → (M l ↔ N l))
    (l : Fin s) (le : l ≤ i.1) : prior M w x l ↔ prior N v y l := by
  unfold prior
  apply forall_congr'
  intro r
  apply forall_congr'
  intro lt
  have z := lt_of_lt_of_le lt le
  obtain ⟨p,q⟩ := e.past r z
  simp only [mask _ z.le,active,invPath,invTag,p,q]

theorem inverse_choice (e : Jump w x v y i) (mask : ∀ l, l ≤ i.1 → (M l ↔ N l)) :
    outgoing M w x i ↔ incoming N v y i := by
  have u := reflect_jump e
  unfold outgoing incoming
  rw [prior_iff e mask _ le_rfl,mask _ le_rfl,u.edge.chosen,← u.digit]

/-- Chronological order, allowing a skipped block at i. -/
theorem chronological (e : Jump w x v y i) (mask : ∀ l, l ≤ i.1 → (M l ↔ N l))
    (chosen : outgoing M w x j) (before : Earlier j i) :
    ∃ k, incoming N v y k ∧ Earlier k i := by
  rcases before with h|⟨h,l⟩
  · have f := chosen.2.2
    obtain ⟨p,q⟩ := e.past _ h
    simp only [invPath,invTag,p,q] at f
    obtain ⟨a,u⟩ := (active_iff (w:=v) (x:=y) (l:=j.1)).mpr ⟨_,f⟩
    exact ⟨(j.1,a),⟨(prior_iff e mask _ h.le).mp chosen.1,(mask _ h.le).mp chosen.2.1,u⟩,
      Or.inl h⟩
  · obtain ⟨d,m,u⟩ := chosen
    rw [h] at d m u
    have p := reflect_jump e
    rw [p.digit] at u
    obtain ⟨k,a,r⟩ := Triad.no_block p.edge u l
    exact ⟨(i.1,k),⟨(prior_iff e mask _ le_rfl).mp d,(mask _ le_rfl).mp m,a⟩,
      Or.inr ⟨rfl,r⟩⟩

end
end Barrier
