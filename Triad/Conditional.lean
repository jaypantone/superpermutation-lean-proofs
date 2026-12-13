import Triad.Reduced

/-! Word-level endpoint theorem from the walk and hook inputs.
There is no assembly, closure-under-transport or spelling hypothesis. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound Nat Cost
variable {n c d q : ℕ} {a xs ys : Word n} {s y z : Fin n}
  {rs ds : Rows (Fin n)} {w : Width} {t : Totals}

def error (c d : ℕ) := 2*budget 2220 (allowance c d)

theorem via_contours (nval : n=(ys++(xs++a)).length+3)
    (r : Records t a.length c d) (b : Seed a s rs ds t)
    (p : Room a xs ys y s z q w) (hook : Pick a xs s q w.A ds) :
    HasSuperpermutationOfLengthAtMost n (envelope n (error c d)) := by
  obtain ⟨vs,us,e⟩ := choose_all p.all.before' b.valid hook
  obtain ⟨i,j,g,k,num⟩ := p.calculate b e r.splitΩ
  have good := e.final p.all b.legal b.valid b.covers
  have pending : ∀ u∈(grow ys us).map Row.base, u.Perm (ys++(xs++a)) := by
    intro u m
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp m
    exact (p.all.after'.rest.base e.hold _ h).2.1
  have printed := aux_word nval p.endpt pending (p.top_legal b) g (p.all.after'.base e.rows) k good
  rw [List.length_map] at printed
  obtain ⟨u,cover,l⟩ := printed
  exact ⟨u,cover,l.trans (Cost.endpoint nval r num.combine)⟩

theorem via_blocks {A : ℕ} (nval : n=(ys++(xs++a)).length+3)
    (r : Records t a.length c d) (b : Seed a s rs ds t)
    (floor : Fresh a s ((y::ys)++xs)) (last : Last (ys++(xs++a)) y s z)
    (slots : xs.length=16) (tail : ys.length≤3) (e : a.length=4*q)
    (supply : (Ext.safe q).card*4^15*(a.length+77)≤A)
    (notMore : A≤Ext.ext a.length 16) (hook : Pick a xs s (2*q) A ds) :
    HasSuperpermutationOfLengthAtMost n (envelope n (error c d)) := by
  obtain ⟨Z,zdef⟩ := Nat.exists_eq_add_of_le notMore
  have size : 3≤q := by have := b.size;omega
  exact via_contours (w:=⟨Ext.ext a.length 16,A,Z⟩) nval r b
    ⟨floor,last,slots,tail,by omega,by rw [slots],zdef,Ext.rate size e zdef supply⟩ hook

end Barrier.Assemble

