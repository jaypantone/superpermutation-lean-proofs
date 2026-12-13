import Triad.Seed

/-! Complete construction from two families and their finite counts.
First account for the component counts, then spell a word. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound Nat Cost

variable {α : Type} {a xs ys : List α} {s y z : α} {rs ds vs us : Rows α}
  {t : Totals} {q : ℕ} {w : Width}

def addCosts (p : Parts) (h R : ℕ) : Pre :=
  ⟨p.N₀+p.N₁+h*R,p.Q₀+p.Q₁,p.J₀+p.J₁,R⟩

def weight (v : Pre) (h : ℕ) := price h*v.N+v.Q+h^2*v.J+2*h*v.R

def prices (rs vs : Rows α) (i j : ℕ) : Parts :=
  ⟨rs.length,vs.length,tax rs,tax vs,i,j⟩

namespace Room
variable (p : Room a xs ys y s z q w) (b : Seed a s rs ds t)
  (e : Space a xs s q w.A ds vs us)

include p b e
theorem small :
    t.Ω*w.V*(grow ys us).length=t.P*w.Z*((ys++(xs++a)).length-1).factorial := by
  have g := p.all.after'.rest.amount e.hold
  rw [e.remaining p.all.before' b.valid (p.total.symm.trans p.remain),b.missing] at g
  rw [p.shift b]
  exact g

theorem calculate (allOrders : t.Ω=t.u+t.P) :
    ∃ i j, Closed (grow ((y::ys)++xs) rs) i ∧ Closed (grow (y::ys) vs) j ∧
      let h := (ys++(xs++a)).length
      let v := prices (grow ((y::ys)++xs) rs) (grow (y::ys) vs) i j
      let u := addCosts v h (grow ys us).length
      Output t w v u a.length h (h-1).factorial 2220 (weight u h) := by
  obtain ⟨i,l,ni⟩ := p.bound b
  obtain ⟨j,m,nj⟩ := e.ports p.all.after' p.even p.sixteen
  have step : (ys++(xs++a)).length.factorial =
      (ys++(xs++a)).length*((ys++(xs++a)).length-1).factorial := by
    have big := p.endpt.size
    conv => lhs; rw [show (ys++(xs++a)).length=(ys++(xs++a)).length-1+1 by omega,Nat.factorial_succ]
    rw [Nat.sub_add_cancel (show 1≤(ys++(xs++a)).length by omega)]
  obtain ⟨u,v⟩ := p.vals b
  obtain ⟨x,g⟩ := e.hook_transfer p.all.after' p.even
  rw [step] at u v
  rw [← p.shift b,step,b.missing] at x g
  rw [← p.shift b,b.missing,← Nat.mul_assoc 30] at nj
  exact ⟨i,j,l,m,by rw [b.scale];exact factorial_pos _,p.pos,b.size,p.span,allOrders,
    p.remain,p.loss,u,x,p.small b e,rfl,v,g,rfl,le_of_eq ni,le_of_eq nj,rfl,le_rfl⟩

end Room

theorem aux_word {n j i : ℕ} {a : Word n} {s y z : Fin n} {rs vs : Rows (Fin n)}
    {ds : List (Word n)}
    (l : n=a.length+3) (u : Last a y s z) (D : ∀ d∈ds, d.Perm a)
    (b : BasedOn (y::a) s rs) (c : Closed rs i)
    (f : BasedOn (y::a) s vs) (g : Closed vs j)
    (full : BlockComplete (y::a) (rs++vs++chartRows ds y s)) :
    HasSuperpermutationOfLengthAtMost n
      (weight (addCosts (prices rs vs i j) a.length ds.length) a.length) := by
  have out := word l u D (base_add b f) (c.append g) full
  rwa [List.length_append,List.map_append,List.sum_append] at out

end Barrier.Assemble

