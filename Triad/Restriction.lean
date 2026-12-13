import Triad.Reserve

namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Transport
variable {α : Type} [DecidableEq α] {a xs x : List α} {s y : α} {rs : Rows α}

def restrictTo (a x : List α) := x.filter (fun u => decide (u∈a))

theorem restrict_self (p : x.Perm a) : restrictTo a x=x :=
  List.filter_eq_self.mpr (fun _ e => decide_eq_true (p.mem_iff.mp e))

theorem restrict_erase (h : y∉a) (x : List α) :
    restrictTo a (eraseSatellite y x)=restrictTo a x := by
  rw [restrictTo,eraseSatellite,List.filter_filter,restrictTo]
  apply List.filter_congr
  intro u _
  by_cases eq : u=y
  · subst u; simp [h]
  simp [eq]

theorem perm_erase (e : y∉a) (p : x.Perm (y::a)) : (eraseSatellite y x).Perm a := by
  have h := p.trans (show (y::a).Perm (a++[y]) from List.perm_append_comm (l₁:=[y]) (l₂:=a))
  exact eraseSatellite_perm_of_perm_append_satellite h e

theorem Fresh.locate (p : Fresh a s xs) (b : BasedOn a s rs)
    (q : x.Perm (xs++a)) (e : Rep rs (restrictTo a x)) :
    Rep (grow xs rs) x := by
  induction xs generalizing x with
  | nil =>
    rw [restrict_self (a:=a) q] at e
    exact e
  | cons y ys ih =>
    have sub : y∉a := fun m => p.new (List.mem_append_right _ m)
    have q' := perm_erase p.new q
    have red : Rep rs (restrictTo a (eraseSatellite y x)) := by rwa [restrict_erase sub]
    obtain ⟨r,h,t⟩ := ih p.rest q' red
    have j := inInsertionBlock_of_cyclicEq_eraseSatellite (q.nodup_iff.mpr p.plain)
      (q.mem_iff.mpr List.mem_cons_self) t
    obtain ⟨v,w,u⟩ := (rows_cyclicEq_iff_inInsertionBlock (p.rest.base b r h).1 _ _).mpr j
    exact ⟨_,List.mem_flatMap.mpr ⟨r,h,w⟩,u⟩

theorem Fresh.refine (p : Fresh a s xs) (b : BasedOn a s rs)
    {us : Rows α} (d : BasedOn (xs++a) s us)
    (q : ∀ r∈us, Rep rs (restrictTo a r.base)) : Refines us (grow xs rs) :=
  fun r e => p.locate b (d r e).2.1 (q r e)

end Barrier.Assemble

