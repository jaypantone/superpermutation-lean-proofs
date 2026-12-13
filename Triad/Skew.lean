import Triad.Four

namespace Hooks
open scoped Fin.CommRing
variable {u v : U} {a b t : F} {z : P}

theorem eq_of_zero {x y : U} (h : x+y=0) : x=y := by
  exact add_right_cancel (h.trans (twice y).symm)

theorem pt_unique (h : pt u a = pt v b) : u = v := by
  have e : a = b := by simpa [pt,axis] using congrArg Prod.fst h
  subst b
  have e' : u + scale a (op u) = v + scale a (op v) :=
    congrArg Prod.snd h
  apply eq_of_zero
  apply simple a
  rw [op_add,scale_add]
  calc
    _ = u + (u + scale a (op u)) + scale a (op v) := by
      rw [← add_assoc,twice,zero_add]
    _ = _ := by rw [e',add_assoc,add_assoc,twice,add_zero]

theorem pt_injective : Function.Injective (fun p : U × F => pt p.1 p.2) := by
  intro x y h
  exact Prod.ext (pt_unique h) (by simpa [pt,axis] using congrArg Prod.fst h)

theorem point_covered (z : P) : ∃! u, Lies z u := by
  have e : Fintype.card (U × F) = Fintype.card P := by
    simp [P,U,F]
  obtain ⟨⟨x,t⟩,rfl⟩ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨pt_injective,e⟩ |>.2 z
  exact ⟨x,⟨t,rfl⟩,fun y hy => by
    obtain ⟨s,h⟩ := hy
    exact pt_unique h.symm⟩

theorem axis_distinct (hne : u ≠ v) (e : axis u a = axis v b) : b = 0 := by
  have ab : a = b := congrArg Prod.fst e
  subst a
  by_contra h
  apply hne
  apply eq_of_zero
  apply proper b _ h
  rw [op_add,scale_add,show scale b (op u) = scale b (op v) from congrArg Prod.snd e,twice]

theorem Lies.unique (x : Lies z u) (y : Lies z v) : u = v := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  exact pt_unique (ha.symm.trans hb)

theorem Lies.slide (x : Lies z u) (t : F) : Lies (z + axis u t) u := by
  obtain ⟨a,rfl⟩ := x
  exact ⟨a+t,by rw [pt,pt,axis_add,add_assoc]⟩

theorem Lies.no_switch (x : Lies z u) (a b : F) (y : Lies (z + axis u a + axis v b) v) :
    u = v := by
  have e := y.slide b
  rw [add_assoc,dble,add_zero] at e
  exact (x.slide a).unique e

theorem Lies.fixed (x : Lies z u) (e : u ≠ v) (a b : F)
    (y : Lies (z + axis u a + axis v b) u) : b = 0 := by
  obtain ⟨s,hs⟩ := x.slide a
  obtain ⟨t,ht⟩ := y
  apply axis_distinct (a:=s+t) e
  rw [hs,pt,pt,add_assoc] at ht
  have q : axis u s + axis v b = axis u t := add_left_cancel ht
  rw [axis_add,← q,← add_assoc,dble,zero_add]

end Hooks
