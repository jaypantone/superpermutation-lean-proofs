import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Induction

/-! A literal two-row replacement when other letters separate the chosen pair. -/
namespace Passage
variable {α : Type*}
abbrev Base (α : Type*) := List α
abbrev Row (α : Type*) := List α × Nat

def head (u : Base α) := u.take (u.length - 2)
def tail (u : Base α) (q : Nat) := head (u.rotate (u.length - q + 1))

inductive Step : Base α → Nat → Base α → Prop
| slide (c : α) (H : List α) (x : α) :
    Step (c :: (H ++ [x])) 0 (H ++ [c,x])
| turn (H : List α) (a b x : α) :
    Step (H ++ [a,b,x]) 2 (x :: (H ++ [b,a]))

inductive Walk : Base α → List (Row α) → Base α → Prop
| stop (u : Base α) : Walk u [] u
| push {u v w : Base α} {q : Nat} {t : List (Row α)}
    (f : Step u q v) (rest : Walk v t w) :
    Walk u ((u,q) :: t) w

theorem Walk.append {u v w : Base α} {r s : List (Row α)}
    (a : Walk u r v) (b : Walk v s w) : Walk u (r++s) w := by
  induction a with
  | stop => exact b
  | push f _ ih => exact .push f (ih b)

theorem pair_head (H : List α) (a b : α) : head (H ++ [a,b]) = H := by
  simp [head]

theorem compatible {u v : Base α} {q : Nat} (h : Step u q v) : tail u q = head v := by
  cases h with
  | slide c H x =>
    unfold tail
    rw [Nat.sub_zero,← List.rotate_rotate,List.rotate_length]
    simp only [List.rotate_cons_succ,List.rotate_zero]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      ((pair_head H x c).trans (pair_head H c x).symm)
  | turn H a b x =>
    unfold tail
    rw [show (H ++ [a,b,x]).length - 2 + 1 = (H ++ [a,b]).length by simp]
    rw [show H ++ [a,b,x] = (H ++ [a,b]) ++ [x] by simp,List.rotate_append_length_eq]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      ((pair_head (x :: H) a b).trans (pair_head (x :: H) b a).symm)


def Turning (H R : List α) (a b x : α) (u : List α) : Prop :=
  ∃ D E, R = D ++ E ∧ u = H ++ (a :: (D ++ [b])) ++ E ++ [x]

/-- The base is linearized immediately after the mobile letter. -/
def Cut (L u : List α) : Prop := List.IsRotated L u

theorem slide_path (X H : List α) (a : α) :
    ∃ t, Walk (X ++ H ++ [a]) t (H ++ X ++ [a]) ∧ t.length = X.length ∧
         ∀ r ∈ t, r.2 = 0 := by
  induction X generalizing H with
  | nil => exact ⟨[], by simpa using (Walk.stop (H ++ [a])),rfl,by simp⟩
  | cons x X ih =>
    obtain ⟨t,w,l,b⟩ := ih (H ++ [x])
    have e := Walk.push (Step.slide x (X ++ H) a) (v:= (X++H)++[x,a])
      (by simpa using w : Walk ((X++H)++[x,a]) t (H ++ (x :: X) ++ [a]))
    refine ⟨_,e,by simp [l],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · exact hr ▸ rfl
    · exact b r hr

theorem turn_path (H R : List α) (a b x : α) :
    ∃ t, Walk (H ++ [a] ++ R ++ [b,x]) t (R ++ [x] ++ H ++ [b,a]) ∧
         t.length = R.length + 1 ∧
         ∀ r ∈ t, r.2 = 2 ∧ ∃ u, Turning H R a b x u ∧ Cut u r.1 := by
  induction R using List.reverseRecOn generalizing H x with
  | nil =>
    refine ⟨_,by simpa using Walk.push (Step.turn H a b x) (.stop _),rfl,?_⟩
    simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl,_,⟨[],[],rfl,by simp⟩,List.IsRotated.refl _⟩
  | append_singleton R y ih =>
    obtain ⟨t,w,l,q⟩ := ih (x :: H) y
    have f : Walk (x :: (H ++ [a] ++ R ++ [b,y])) t
        ((R ++ [y]) ++ [x] ++ H ++ [b,a]) := by simpa using w
    have e := Walk.push (Step.turn (H ++ [a] ++ R) y b x) f
    refine ⟨_,by simpa using e,by simp [l],?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with hr | hr
    · subst r
      exact ⟨rfl,_,⟨R ++ [y],[],by simp, by simp⟩,List.IsRotated.refl _⟩
    obtain ⟨c,u,⟨D,E,rfl,hu⟩,hc⟩ := q r hr
    refine ⟨c,_,⟨D,E ++ [y],by simp,rfl⟩,?_⟩
    apply List.IsRotated.trans _ hc
    simp only [hu,List.cons_append]
    simpa [List.append_assoc] using
      List.isRotated_concat x (H ++ [a] ++ D ++ [b] ++ E ++ [y])


theorem literal (H R : List α) (a b x : α) :
    ∃ r s : List (Row α),
      Walk (H ++ [a] ++ R ++ [b,x]) (r ++ s) (H ++ [b] ++ R ++ [x,a]) ∧
      r.length = R.length + 1 ∧ s.length = R.length + 1 ∧
      (∀ p ∈ r, p.2 = 2 ∧ ∃ u, Turning H R a b x u ∧ Cut u p.1) ∧
      (∀ p ∈ s, p.2 = 0) := by
  obtain ⟨r,f,l,g⟩ := turn_path H R a b x
  obtain ⟨s,v,m,w⟩ := slide_path (R ++ [x]) (H ++ [b]) a
  refine ⟨r,s,f.append ?_,l,by simpa using m,g,w⟩
  simpa using v

/-- The row containing a split of R has P, U, V, Q as its four lists. -/
structure LocalRow (α : Type*) where
  p : List α
  u : List α
  v : List α
  q : List α

structure Route (α : Type*) where
  p : List α
  r : List α
  q : List α
  i : Nat
  valid : i ≤ r.length

def encode (g : Route α) : LocalRow α :=
  ⟨g.p,g.r.take g.i,g.r.drop g.i,g.q⟩

def decode (h : LocalRow α) : Route α :=
  ⟨h.p,h.u++h.v,h.q,h.u.length,by simp⟩

theorem routing : Function.Bijective (encode (α:=α)) := by
  have left : Function.LeftInverse decode (encode (α:=α)) := by
    intro g
    rcases g with ⟨p,r,q,i,w⟩
    simp [decode,encode,min_eq_left w]
  have right : Function.RightInverse decode (encode (α:=α)) := by
    intro h
    cases h
    simp [decode,encode]
  exact ⟨left.injective,right.surjective⟩

end Passage
