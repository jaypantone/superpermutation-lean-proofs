import Triad.ChartJoin

/-! A literal superpermutation from any sufficiently large pre-family.
Pending bases receive the discounted two-chart construction. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Partition
variable {α : Type} {a d : List α} {ds : List (List α)} {y s z : α}
  {j h : ℕ} {rs qs : Rows α}

def chartRows (ds : List (List α)) (y s : α) := ds.flatMap (fun d => fullChart d y s)

structure Last (a : List α) (y s z : α) : Prop where
  size : 2 ≤ a.length
  fresh : a.Nodup
  ynew : y∉a
  snew : s∉a
  znew : z∉a
  sy : s≠y
  zy : z≠y
  zs : z≠s

namespace Last
variable (u : Last a y s z)
include u

theorem based (D : ∀ d∈ds, d.Perm a) : BasedOn (y::a) s (chartRows ds y s) := by
  intro r m
  obtain ⟨d,e,f⟩ := List.mem_flatMap.mp m
  have eq := D _ e
  have data := fullChart_valid (eq.nodup_iff.mpr u.fresh) (mt eq.mem_iff.mp u.ynew)
    (mt eq.mem_iff.mp u.snew) u.sy _ f
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp f
  refine ⟨data,?_,rfl,Or.inl (fullChartAt_length _ _ _ _).symm⟩
  exact (List.perm_append_comm (l₁:=rot d n) (l₂:=[y])).trans (((rot_perm _ _).trans eq).cons _)

theorem bill (D : ∀ d∈ds, d.Perm a) :
    Spells (Completion.packingRows (chartRows ds y s) z)
      (ds.length*(Cost.price a.length*a.length+2*a.length)) := by
  unfold Completion.packingRows chartRows
  rw [List.flatMap_assoc]
  apply Spells.many
  intro d e
  have q := D _ e
  have size := u.size
  exact charts q.length_eq (by omega) (q.nodup_iff.mpr u.fresh)
    (mt q.mem_iff.mp u.ynew) (mt q.mem_iff.mp u.snew) u.sy (mt q.mem_iff.mp u.znew) u.zy u.zs

theorem spelling (D : ∀ d∈ds, d.Perm a) (b : BasedOn (y::a) s rs) (c : Closed rs j) :
    Spells (Completion.packingRows (rs++chartRows ds y s) z)
      (Cost.price a.length*(rs.length+a.length*ds.length)+(rs.map Row.charge).sum+
        a.length^2*j+2*a.length*ds.length) := by
  have l := c.spell b rfl u.size (by simp [u.zy,u.znew]) u.zs
  have q := l.append (u.bill D)
  unfold Completion.packingRows
  rw [List.flatMap_append]
  exact q.mono (le_of_eq (by ring))

theorem all [DecidableEq α] (D : ∀ d∈ds, d.Perm a) (b : BasedOn (y::a) s rs)
    (c : Closed rs j) (g : BlockComplete (y::a) (rs++chartRows ds y s)) :
    ∃ w, (∀ p : List α, p.Perm (z::((y::a)++[s])) → p.IsInfix w) ∧
      w.length ≤ Cost.price a.length*(rs.length+a.length*ds.length)+(rs.map Row.charge).sum+
        a.length^2*j+2*a.length*ds.length := by
  have data : BasedOn (y::a) s (rs++chartRows ds y s) :=
    fun r m => (List.mem_append.mp m).elim (b r) (u.based D r)
  obtain ⟨w,cover,e⟩ := u.spelling D b c
  refine ⟨_,?_,e⟩
  intro p m
  obtain ⟨r,mem,q⟩ := Completion.packingRows_cover data g
    (List.nodup_cons.mpr ⟨u.ynew,u.fresh⟩) (by simp) (by simp [u.sy,u.snew])
      (by simp [u.zy,u.znew]) u.zs m
  exact cover _ mem p q

end Last

theorem word {n : ℕ} {a : Word n} {y s z : Fin n} {rs : Rows (Fin n)} {ds : List (Word n)}
    (l : n=a.length+3) (u : Last a y s z) (D : ∀ d∈ds, d.Perm a) (b : BasedOn (y::a) s rs)
    (c : Closed rs j) (g : BlockComplete (y::a) (rs++chartRows ds y s)) :
    HasSuperpermutationOfLengthAtMost n
      (Cost.price a.length*(rs.length+a.length*ds.length)+(rs.map Row.charge).sum+
        a.length^2*j+2*a.length*ds.length) := by
  have q : IsPermutation (z::((y::a)++[s])) := by
    refine ⟨by simp;omega,?_⟩
    rw [List.nodup_cons]
    refine ⟨by simp [u.zs,u.zy,u.znew],?_⟩
    apply (List.perm_append_comm (l₁:=y::a) (l₂:=[s])).nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨by simp [u.sy,u.snew],List.nodup_cons.mpr ⟨u.ynew,u.fresh⟩⟩
  obtain ⟨w,p,e⟩ := u.all D b c g
  exact ⟨w,fun x hx => p x (((isPermutation_iff_perm_finRange x).mp hx).trans
    ((isPermutation_iff_perm_finRange _).mp q).symm),e⟩

end Barrier.Assemble

