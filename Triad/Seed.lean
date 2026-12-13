import Triad.TransportCost
import Triad.FactorialEnd

/-! Inputs to the word theorem. The supply of hooks over an old
circular order will only be used on nondesignated orders. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound Nat Cost
variable {α : Type}

structure Seed (a : List α) (s : α) (rs ds : Rows α) (t : Totals) : Prop where
  size : 23≤a.length
  scale : t.Ω=(a.length-1).factorial
  count : rs.length=t.u+t.D
  price : tax rs=t.Q
  missing : ds.length=t.P
  curves : Closed rs t.J
  legal : BasedOn a s rs
  valid : BasedOn a s ds
  covers : BlockComplete a (rs++ds)

structure Room (a xs ys : List α) (y s z : α) (q : ℕ) (w : Width) : Prop where
  all : Fresh a s ((y::ys)++xs)
  endpt : Last (ys++(xs++a)) y s z
  sixteen : xs.length=16
  tail : ys.length≤3
  even : a.length=2*q
  total : w.V=Ext.ext a.length xs.length
  remain : w.V=w.A+w.Z
  loss : a.length*w.Z≤2220*w.V

variable {a xs ys : List α} {s y z : α} {rs ds : Rows α}
  {t : Totals} {q : ℕ} {w : Width}

namespace Room
variable (p : Room a xs ys y s z q w)
include p

theorem span : a.length≤(ys++(xs++a)).length ∧ (ys++(xs++a)).length≤a.length+19 := by
  have := p.tail
  rw [List.length_append,List.length_append,p.sixteen]
  omega

theorem pos : 0<w.V := by
  rw [p.total]
  have := p.all.enough
  exact lt_of_lt_of_le (Nat.pow_pos (by omega)) (Ext.lower _ _)

theorem shift (b : Seed a s rs ds t) :
    t.Ω*w.V=((xs++a).length-1).factorial := by
  have := b.size
  rw [b.scale,p.total,ratio _ (by omega),List.length_append]

theorem top : Fresh a s (y::(ys++xs)) := p.all

theorem vals (b : Seed a s rs ds t) :
    t.Ω*(grow ((y::ys)++xs) rs).length=(t.u+t.D)*(ys++(xs++a)).length.factorial ∧
    t.Ω*tax (grow ((y::ys)++xs) rs)=t.Q*(ys++(xs++a)).length.factorial := by
  obtain ⟨n,c⟩ := p.top.main b.legal
  rw [List.append_assoc,b.count] at n
  rw [List.append_assoc,b.price] at c
  rw [b.scale]
  exact ⟨n,c⟩

theorem bound (b : Seed a s rs ds t) :
    ∃ J, Closed (grow ((y::ys)++xs) rs) J ∧
      t.Ω*J=(a.length-1)*t.J*((ys++(xs++a)).length-1).factorial := by
  obtain ⟨j,c,e⟩ := p.top.direct b.legal b.curves
  rw [List.append_assoc] at e
  exact ⟨j,c,by rw [b.scale];exact e⟩

theorem top_legal (b : Seed a s rs ds t) :
    BasedOn (y::(ys++(xs++a))) s (grow ((y::ys)++xs) rs) := by
  have h := p.top.base b.legal
  rw [List.cons_append,List.append_assoc] at h
  exact h

end Room
end Barrier.Assemble

