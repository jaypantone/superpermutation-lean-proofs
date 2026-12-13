import Triad.Multipliers
import Triad.Restriction

/-! Hooks are counted over a single starting order first. All numbers
in the later transport account for the actual occurrences. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Transport
variable {α : Type} {q j : ℕ} {ts : List (Rows α)} {a xs ys x : List α}
  {s y : α} {rs us : Rows α} {r : Row α}

def HookFamily (q : ℕ) (rs : Rows α) :=
  ∃ ts : List (Rows α), ts.flatten=rs ∧
    ∀ t∈ts, ClosedTrail t ∧ t.length=q*(2*q+77) ∧ tax t=60*q

theorem hook_sums (h : ∀ t∈ts, ClosedTrail t ∧ t.length=q*(2*q+77) ∧ tax t=60*q) :
    ts.flatten.length=ts.length*(q*(2*q+77)) ∧ tax ts.flatten=ts.length*(60*q) := by
  induction ts with
  | nil => simp [tax]
  | cons t ts ih =>
    obtain ⟨e,d⟩ := ih (fun u m => h _ (List.mem_cons_of_mem _ m))
    obtain ⟨_,l,g⟩ := h _ List.mem_cons_self
    rw [List.flatten_cons,List.length_append,List.length_cons,tax_append,e,d,l,g]
    constructor <;> ring

namespace HookFamily

theorem nil (q : ℕ) : HookFamily q ([] : Rows α) := ⟨[],rfl,by simp⟩

theorem append (a : HookFamily q rs) (b : HookFamily q us) : HookFamily q (rs++us) := by
  obtain ⟨t,rfl,c⟩ := a
  obtain ⟨w,rfl,d⟩ := b
  exact ⟨t++w,List.flatten_append,fun u e => (List.mem_append.mp e).elim (c _) (d _)⟩

theorem bill (a : HookFamily q rs) : (2*q+77)*tax rs=60*rs.length := by
  obtain ⟨t,rfl,c⟩ := a
  obtain ⟨l,g⟩ := hook_sums c
  rw [l,g]
  ring

theorem initial (a : HookFamily q rs) (y : α) (ok : Normal (2*q+16) rs) :
    ∃ J, Closed (packingRows rs y) J ∧ (2*q)*(2*q+77)*J=30*rs.length := by
  obtain ⟨t,rfl,c⟩ := a
  have p := Closed.many t (fun u => packingRows u y) (i:=15) (by
    intro u m
    obtain ⟨g,e,d⟩ := c _ m
    exact Closed.hook y q g (fun r w => ok r (List.mem_flatten.mpr ⟨u,m,w⟩)) e d)
  have eq (t : List (Rows α)) :
      t.flatMap (fun u => packingRows u y)=packingRows t.flatten y := by
    induction t with
    | nil => rfl
    | cons u t ih => simp [packingRows] at ih ⊢;exact ih
  rw [eq] at p
  exact ⟨_,p,by rw [(hook_sums c).1];ring⟩

theorem transport (a : HookFamily q rs) (p : Fresh x s xs) (ne : xs≠[])
    (l : x.length=2*q+16) (b : BasedOn x s rs) :
    ∃ J, Closed (grow xs rs) J ∧
      (x.length-1).factorial*(2*q)*(2*q+77)*J=30*rs.length*((xs++x).length-2).factorial := by
  have split : ∃ ys y, xs=ys++[y] := by
    induction xs using List.reverseRecOn with
    | nil => contradiction
    | append_singleton ys y _ => exact ⟨_,_,rfl⟩
  obtain ⟨ys,y,rfl⟩ := split
  have norm := normal b
  rw [l] at norm
  obtain ⟨j,t,e⟩ := a.initial y norm
  obtain ⟨J,c,d⟩ := p.after'.contours (p.before'.base b) t
  have g : (([y]++x).length-2).factorial=(x.length-1).factorial := by simp
  rw [g] at d
  refine ⟨_,by rw [grow_cat];exact c,?_⟩
  rw [List.append_assoc]
  calc
    _ = ((x.length-1).factorial*J)*((2*q)*(2*q+77)) := by ring
    _ = ((2*q)*(2*q+77)*j)*((ys++([y]++x)).length-2).factorial := by rw [d];ring
    _ = _ := by rw [e]

end HookFamily
end Barrier.Assemble

