import Triad.Windows

/-! The ten local pictures. t=0 is one slide before the hook,
t=8 just after it and t=9 one slide later. -/
namespace Barrier.Lap
open Hooks
abbrev Time := Fin 10

def lead : Time → ℕ
  | 0 => 0
  | 1 | 2 | 3 => 1
  | 4 | 5 | 6 => 2
  | _ => 3

def across : Time → ℕ
  | 0 | 3 | 6 | 9 => 1
  | _ => 0

def direct : Time → Bool
  | 0 | 1 | 5 | 6 | 7 => true
  | _ => false

def front (x y : U) (t : Time) := if direct t then x else y
def back (x y : U) (t : Time) := if direct t then y else x

theorem column_lengths : ∀ i : Time, lead i≤3 ∧ across i<2 ∧ lead i+across i≤4 :=
  by decide +kernel

theorem code_unique : ∀ i j : Time, direct i=direct j → across i=across j → lead i=lead j → i=j :=
  by decide +kernel

variable {α : Type} {u v : List α} {x y z w : U} {i j : Time} {q r : Packet α}

theorem order_cases (a : front x y i=front z w j) (b : back x y i=back z w j) :
    (x=z ∧ y=w ∧ direct i=direct j) ∨ (x=w ∧ y=z) := by
  unfold front at a
  unfold back at b
  cases e : direct i <;> cases f : direct j <;> simp [e,f] at a b ⊢ <;> tauto

def seam (u v : List α) (x y : U) (i : Time) (q : Packet α) :=
  (u,back x y i)::(q++[(v,front x y i)])

theorem seam_eq {u' v' : List α} (h : seam u v x y i q=seam u' v' z w j r) :
    u=u' ∧ v=v' ∧ q=r ∧ front x y i=front z w j ∧ back x y i=back z w j := by
  obtain ⟨a,b⟩ := List.cons.inj h
  obtain ⟨c,d⟩ := split_last b
  exact ⟨(Prod.mk.inj a).1,(Prod.mk.inj d).1,c,(Prod.mk.inj d).2,(Prod.mk.inj a).2⟩

structure AtPair (a : List α) (p : ℕ) (x y : U) (i : Time) (q : Packet α) : Prop where
  ne : x≠y
  present : On a p q
  short : Close q
  loc : ∃ u v r, q=seam u v x y i r ∧ u.length=across i
  norm : ∃ f, Select f x ∧ f y=dye (p+5-lead i) ∧
    Ink 2 (fun k => k≠x ∧ k≠y) f p (shape q)

namespace AtPair
variable {a : List α} {p l : ℕ}
variable (b : Base a) (h : AtPair a p x y i q) (g : AtPair a l z w j r)

include b h g in
theorem unique (e : List.IsRotated (emit q) (emit r)) :
    q=r ∧ x=z ∧ y=w ∧ i=j := by
  have eq := h.short.unique g.short e
  subst r
  have k := h.present.origin b g.present
  obtain ⟨u,v,t,d,m⟩ := h.loc
  obtain ⟨u',v',t',d',m'⟩ := g.loc
  obtain ⟨s,_,_,v₁,v₂⟩ := seam_eq (d.symm.trans d')
  have gap : across i=across j := by rw [← m,← m',s]
  obtain ⟨f,fa,fy,fp⟩ := h.norm
  obtain ⟨c,ca,cy,cp⟩ := g.norm
  have adj := cp.modEq k.symm
  have cases' := order_cases v₁ v₂
  have info := recognize fa h.ne (g:=c) (fun a ha hb =>
    fp.agree adj (by rw [people_shape]; exact h.present.complete _)
      ⟨ha,hb⟩ (by rcases cases' with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩))
  have no : y≠z := fun u => info.1 (by rw [u];exact ca)
  obtain ⟨rfl,rfl,same⟩ := cases'.resolve_right (fun a => no a.2)
  have q' := info.2.mp ca
  rw [fy,cy,dye_iff] at q'
  have := column_lengths i
  have := column_lengths j
  exact ⟨rfl,rfl,rfl,code_unique i j same gap (by omega)⟩

end AtPair
end Barrier.Lap

