import Triad.Packets

/-! Record normalized coordinates at each fresh letter. With extra
weight zero we read the queue of adjusted spacings. With weight two
we read the actual gaps. -/
namespace Barrier.Lap
open Hooks
open scoped Fin.CommRing

def res (p : ℕ) : Fin 4 := ⟨p%4,by omega⟩
def dye (p : ℕ) := bit (res p)

theorem dye_iff {a b : ℕ} : dye a=dye b ↔ a%4=b%4 := by
  exact ⟨fun e => congrArg Fin.val (bit_laws.1 _ _ e),
    fun e => congrArg bit (Fin.ext e : res a=res b)⟩

theorem dye_two (a : ℕ) : dye (a+2)=dye a+al := by
  rw [dye,dye,← bit_laws.2]
  apply congrArg bit
  apply Fin.ext
  simp [res,Fin.val_add]

def Ink (r : ℕ) (P : U → Prop) (f : Residue) : ℕ → Queue → Prop
  | _, [] => True
  | p, (n,y)::q => (P y → f y=dye (p+n)) ∧ Ink r P f (p+n+r) q

def wt (r : ℕ) (q : Queue) := draw q + r*q.length

variable {r p l n : ℕ} {f g : Residue} {x : U} {q u v : Queue} {P T : U → Prop}

theorem ink_cons : Ink r P f p ((n,x)::q) ↔ (P x → f x=dye (p+n)) ∧
    Ink r P f (p+n+r) q := Iff.rfl

@[simp] theorem wt_sum (r : ℕ) (u v : Queue) : wt r (u++v)=wt r u+wt r v := by
  simp [wt,Nat.mul_add]
  omega

theorem ink_sum : Ink r P f p (u++v) ↔ Ink r P f p u ∧ Ink r P f (p+wt r u) v := by
  induction u generalizing p with
  | nil => simp [Ink,wt,draw]
  | cons a u ih =>
    obtain ⟨n,x⟩ := a
    rw [List.cons_append,ink_cons,ink_cons,ih,and_assoc]
    have z : p+wt r ((n,x)::u)=p+n+r+wt r u := by
      simp [wt,Nat.mul_succ]
      omega
    rw [z]

namespace Ink

theorem modEq (a : Ink r P f p q) (e : p%4=l%4) : Ink r P f l q := by
  induction q generalizing p l with
  | nil => trivial
  | cons c q ih =>
    obtain ⟨n,x⟩ := c
    exact ⟨fun w => (a.1 w).trans (dye_iff.mpr (by omega)),ih a.2 (by omega)⟩

theorem agree (a : Ink r P f p q) (b : Ink r T g p q)
    (h : x∈people q) (c : P x) (d : T x) : f x=g x := by
  induction q generalizing p with
  | nil => contradiction
  | cons y q ih =>
    obtain ⟨_,w⟩ := y
    rcases List.mem_cons.mp h with rfl|z
    · exact (a.1 c).trans (b.1 d).symm
    exact ih a.2 b.2 z

theorem weaken (a : Ink r P f p q) (h : ∀ x ∈ people q, T x → P x) : Ink r T f p q := by
  induction q generalizing p with
  | nil => trivial
  | cons y q ih =>
    cases y
    exact ⟨fun w => a.1 (h _ List.mem_cons_self w),
      ih a.2 (fun x e => h x (List.mem_cons_of_mem _ e))⟩

theorem add_two (a : Ink r P f p q) :
    Ink r P (fun i => f i+al) (p+2) q := by
  induction q generalizing p with
  | nil => trivial
  | cons y q ih =>
    obtain ⟨n,x⟩ := y
    refine ⟨fun w => ?_,(ih a.2).modEq (by omega)⟩
    change f x+al=_
    rw [a.1 w,← dye_two]
    exact dye_iff.mpr (by omega)

theorem turn (a : Ink r P f p (u++v)) (e : wt r (u++v)%4=0) :
    Ink r P f (p+wt r u) (v++u) := by
  obtain ⟨b,c⟩ := ink_sum.mp a
  rw [wt_sum] at e
  exact ink_sum.mpr ⟨c,b.modEq (by omega)⟩

end Ink

def Picked (x : U) (r p : ℕ) (q : Queue) :=
  ∃ f, Select f x ∧ Ink r (fun i => i≠x) f p q

theorem Picked.parity (a : Picked x r p q) (e : p%2=l%2) : Picked x r l q := by
  obtain ⟨f,s,i⟩ := a
  by_cases h : p%4=l%4
  · exact ⟨_,s,i.modEq h⟩
  exact ⟨_,by unfold Select;rw [Hooks.rotate];exact s,i.add_two.modEq (by omega)⟩

theorem Picked.turn (a : Picked x r p (u++v)) (e : wt r (u++v)%4=0) :
    Picked x r (p+wt r u) (v++u) := by
  obtain ⟨f,s,i⟩ := a
  exact ⟨_,s,i.turn e⟩

end Barrier.Lap

