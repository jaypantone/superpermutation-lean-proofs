import Triad.Star

/-! Any path returning to the starting head closes the trail. Match
the desired head a symbol at a time, with at most two star exchanges
per symbol. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} {a u v w : List α} {s x y : α} {c d : ℕ}

namespace Path

theorem pivot (g : lawful a s) (W u : List α) (h : x∈u) :
    ∃ V, (V++[x]).Perm u ∧ Path a s (W++u) (W++(V++[x])) (a.length-1) := by
  obtain ⟨H,t,rfl⟩ := List.mem_iff_append.mp h
  cases t using List.reverseRecOn with
  | nil => exact ⟨H,List.Perm.refl _,(stay _ _ _).weaken (by omega)⟩
  | append_singleton U y =>
    refine ⟨H++y::U,?_,?_⟩
    · suffices (y::(U++[x])).Perm (x::(U++[y])) from by
        simpa using this.append_left H
      exact (List.Perm.cons y List.perm_middle).trans
        ((List.Perm.swap _ _ _).trans (List.Perm.cons x List.perm_middle.symm))
    simpa using star g (W++H) U x y

theorem place (g : lawful a s) (W : List α) (h : u.Perm (x::v)) :
    ∃ V, V.Perm v ∧ Path a s (W++u) (W++x::V) (2*(a.length-1)) := by
  obtain ⟨L,e,p⟩ := pivot g W u (x:=x) (h.mem_iff.mpr List.mem_cons_self)
  cases L with
  | nil =>
    exact ⟨[],(e.trans h).cons_inv,p.weaken (by omega)⟩
  | cons y U =>
    refine ⟨U++[y],?_,?_⟩
    · have t : (x::(U++[y])).Perm (y::(U++[x])) :=
        (List.Perm.cons x List.perm_middle).trans
          ((List.Perm.swap _ _ _).trans (List.Perm.cons y List.perm_middle.symm))
      exact (t.trans (e.trans h)).cons_inv
    exact (p.join (star g W U y x)).weaken (by omega)

theorem sort (g : lawful a s) (W : List α) (p : u.Perm v) :
    Path a s (W++u) (W++v) (v.length*(2*(a.length-1))) := by
  induction v generalizing W u with
  | nil => rw [p.eq_nil,List.length_nil,zero_mul];exact stay _ _ _
  | cons x v ih =>
    obtain ⟨V,h,t⟩ := place g W p
    have c := ih (W++[x]) h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact t.join (by simpa using c)

theorem reach (g : lawful a s) (p : u.Perm a) (q : v.Perm a) :
    ∃ L : Rows α, BasedOn a s L ∧ Chain (Passage.head u) L (Passage.head v) ∧
      L.length≤2*a.length*(a.length-1) ∧ tax L=0 := by
  have h := sort g [] (p.trans q.symm)
  rw [List.nil_append,List.nil_append,q.length_eq,show a.length*(2*(a.length-1))=2*a.length*(a.length-1) by ring] at h
  exact (h p).2

end Path

theorem closure {t : List (Passage.Row α)} (g : lawful a s)
    (h : Passage.Walk u t v) (p : u.Perm a) (ne : t≠[]) :
    ∃ L : Rows α, BasedOn a s L ∧ ClosedTrail (t.map (emitRow s)++L) ∧
      L.length≤2*a.length*(a.length-1) ∧ tax L=0 := by
  obtain ⟨L,b,e,l,f⟩ := Path.reach g ((walk_perm h).symm.trans p) p
  exact ⟨L,b,((walk_chain s h).append e).closed (by simp [ne]),l,f⟩

end Barrier.Assemble

