import Triad.Layers

/-! From actual ordered pairs of distinct letters to one tape path.
Letters can be any type. All prefix tests use the digit function of that
letter, so the tail digits of a new mobile can be arbitrary. -/
namespace Triad
open Classical
noncomputable section

variable {s t : ℕ} {α : Type*}

structure Block (s : ℕ) where
  level : Fin s
  name : Tag s
  pad : ∀ r, level ≤ r → name r = 0

abbrev Site (s t : ℕ) := Block s × Fin t

def key (x : Tag s) (l : Fin s) : Block s :=
  ⟨l,fun r => if r < l then x r else 0,fun _ h => ite_eq_right (not_lt.mpr h)⟩

def atSlot (x : Tag s) (i : Slot s t) : Site s t := (key x i.1,i.2)

theorem key_eq {x y : Tag s} (l : Fin s) (h : ∀ r, r < l → x r = y r) :
    key x l = key y l := by
  unfold key
  congr 1
  funext r
  split
  · apply h; assumption
  · rfl

theorem key_injective (x : Tag s) : Function.Injective (key x) :=
  fun _ _ h => congrArg Block.level h

structure Board (α : Type*) (s t : ℕ) where
  mobile : α
  pair : Site s t → α × α

namespace Board
variable (tag : α → Tag s) (B : Board α s t)

def front (a : Site s t) : Tag s := tag (B.pair a).1
def rear (a : Site s t) : Tag s := tag (B.pair a).2
def digit (a : Site s t) : Color := down (B.front tag a a.1.level)
def path : Path s t := fun l j => B.digit tag (key (tag B.mobile) l,j)

def Fit (a : Site s t) : Prop :=
  key (B.front tag a) a.1.level = a.1 ∧
  key (B.rear tag a) a.1.level = a.1 ∧
  B.rear tag a a.1.level = up (B.front tag a a.1.level)

def Ready : Prop := ∀ a, B.Fit tag a

def spin (a : Site s t) : Board α s t :=
  ⟨(B.pair a).1,Function.update B.pair a ((B.pair a).2,B.mobile)⟩

def unspin (a : Site s t) : Board α s t :=
  ⟨(B.pair a).2,Function.update B.pair a (B.mobile,(B.pair a).1)⟩

@[simp] theorem spin_pair (a : Site s t) :
    (B.spin a).pair a = ((B.pair a).2,B.mobile) := Function.update_self _ _ _

@[simp] theorem unspin_pair (a : Site s t) :
    (B.unspin a).pair a = (B.mobile,(B.pair a).1) := Function.update_self _ _ _

@[simp] theorem spin_unspin (a : Site s t) : (B.spin a).unspin a = B := by
  simp [unspin,spin]

@[simp] theorem unspin_spin (a : Site s t) : (B.unspin a).spin a = B := by
  simp [spin,unspin]

theorem same (a b : Site s t) (h : b ≠ a) : (B.spin a).pair b = B.pair b :=
  Function.update_of_ne h _ _

theorem restore (a b : Site s t) (h : b ≠ a) : (B.unspin a).pair b = B.pair b :=
  Function.update_of_ne h _ _

theorem fit_eq {C : Board α s t} {a : Site s t} (h : B.pair a = C.pair a) :
    B.Fit tag a ↔ C.Fit tag a := by simp only [Fit,front,rear,h]

variable {tag B}

theorem preconditions {a : Site s t} (hb : B.Ready tag) (hc : (B.spin a).Ready tag) :
    key (tag B.mobile) a.1.level = a.1 ∧
    tag B.mobile a.1.level = B.digit tag a ∧
    tag (B.spin a).mobile a.1.level = up (B.digit tag a) ∧
    (B.spin a).digit tag a = up (B.digit tag a) := by
  obtain ⟨_,n,u⟩ := hc a
  rw [rear,spin_pair] at n u
  rw [front,spin_pair] at u
  change tag B.mobile _ = up (B.rear tag a _) at u
  rw [(hb a).2.2] at u
  have e : ∀ z, up (up z) = down z := by decide
  refine ⟨n,u.trans (e _),?_,?_⟩
  · simp [digit,spin,front]
  · rw [digit,digit]
    have f : (B.spin a).front tag a = B.rear tag a := by rw [front,spin_pair];rfl
    rw [f,(hb a).2.2,down_up,up_down]

theorem ready_spin {a : Site s t} (hb : B.Ready tag)
    (hk : key (tag B.mobile) a.1.level = a.1)
    (h : tag B.mobile a.1.level = B.digit tag a) : (B.spin a).Ready tag := by
  intro b
  by_cases e : b = a
  · subst b
    have ne : ∀ z, down z = up (up z) := by decide
    have h' := (hb a).2.2
    unfold Fit front rear
    rw [spin_pair]
    refine ⟨(hb a).2.1,hk,?_⟩
    change tag B.mobile _ = up (B.rear tag a _)
    rw [h',h,digit,ne]
  · rw [fit_eq tag _ (B.same a b e)]
    exact hb b

theorem ready_unspin {a : Site s t} (hb : B.Ready tag)
    (hk : key (tag B.mobile) a.1.level = a.1)
    (h : tag B.mobile a.1.level = B.digit tag a) : (B.unspin a).Ready tag := by
  intro b
  by_cases e : b = a
  · subst b
    unfold Fit front rear
    rw [unspin_pair]
    refine ⟨hk,(hb a).1,?_⟩
    change B.front tag a _ = up (tag B.mobile _)
    rw [h,digit,up_down]
  · rw [fit_eq tag _ (B.restore a b e)]
    exact hb b

end Board
end
end Triad
