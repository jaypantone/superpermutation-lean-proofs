import Triad.LiftArc
import Mathlib.Data.List.Sort

/-! Anchor gaps in reverse chronological order. Words are cut before
the anchor of the last gap. The alphabet can be arbitrary. -/
namespace Barrier.Lift
variable {α : Type} {g : ℕ}

abbrev Gaps (α : Type) (g : ℕ) := Fin g → List α
abbrev Plan (α : Type) (g : ℕ) := Fin g → α

def order (g : ℕ) := (List.finRange g).reverse
def band (A : Plan α g) (W : Gaps α g) (i : Fin g) := A i::W i
def word (A : Plan α g) (W : Gaps α g) := (order g).flatMap (band A W)
def earlier (i : Fin g) := (order g).filter (fun j => decide (i<j))
def later (i : Fin g) := (order g).filter (fun j => decide (j < i))
def left (A : Plan α g) (W : Gaps α g) (i : Fin g) :=
  (earlier i).flatMap (band A W)++[A i]
def right (A : Plan α g) (W : Gaps α g) (i : Fin g) :=
  (later i).flatMap (band A W)

variable {A : Plan α g} {W Z : Gaps α g} {i j : Fin g} {u v : List α} {x : α} {n : ℕ}

theorem order_all (i : Fin g) : i∈order g := by simp [order,List.mem_finRange]
theorem order_once (g : ℕ) : (order g).Nodup := by simp [order,List.nodup_finRange]
theorem order_rev (g : ℕ) : (order g).Pairwise (fun i j => j < i) :=
  List.pairwise_reverse.mpr (List.pairwise_lt_finRange _)

theorem order_split {s t : List (Fin g)} (e : order g=s++i::t) :
    earlier i=s ∧ later i=t := by
  have r := order_rev g
  rw [e,List.pairwise_append] at r
  have l (j) (u : j∈s) : i<j := r.2.2 j u i List.mem_cons_self
  have k (j) (u : j∈t) : j < i := (List.pairwise_cons.mp r.2.1).1 j u
  simp only [earlier,later,e,List.filter_append,List.filter_cons,lt_self_iff_false,decide_false,
    Bool.false_eq_true,ite_false]
  rw [List.filter_eq_self.mpr (fun j u => decide_eq_true (l j u)),
    List.filter_eq_nil_iff.mpr (fun j u => by simp [(k j u).not_gt]),
    List.filter_eq_nil_iff.mpr (fun j u => by simp [(l j u).not_gt]),
    List.filter_eq_self.mpr (fun j u => decide_eq_true (k j u))]
  simp

theorem order_parts (i : Fin g) : order g=earlier i++i::later i := by
  obtain ⟨s,t,e⟩ := List.append_of_mem (order_all i)
  rw [(order_split e).1,(order_split e).2,e]

theorem pieces (A : Plan α g) (W : Gaps α g) (i : Fin g) :
    word A W=left A W i++(W i++right A W i) := by
  rw [word,order_parts i]
  simp [left,right,band]

theorem fixed (i : Fin g) (off : ∀ j, j≠i → W j=Z j) :
    left A W i=left A Z i ∧ right A W i=right A Z i := by
  have h (j : Fin g) (p : j≠i) : band A W j=band A Z j := by simp [band,off j p]
  exact ⟨congrArg (· ++ [A i]) (List.flatMap_congr
    (fun _ e => h _ (of_decide_eq_true (List.mem_filter.mp e).2).ne')),
    List.flatMap_congr (fun _ e => h _ (of_decide_eq_true (List.mem_filter.mp e).2).ne)⟩

theorem replace (A : Plan α g) (W : Gaps α g) (i : Fin g) (L : List α) :
    word A (Function.update W i L)=left A W i++(L++right A W i) := by
  obtain ⟨a,b⟩ := fixed (A:=A) (W:=Function.update W i L) (Z:=W) i
    (fun j e => Function.update_of_ne e _ _)
  rw [pieces _ _ i,a,b,Function.update_self]

theorem left_pos (A : Plan α g) (W : Gaps α g) (i : Fin g) : 0<(left A W i).length := by
  simp [left]

theorem reverse_order (A : Plan α g) (W : Gaps α g) (e : i<j) :
    (left A W j).length+(W j).length < (left A W i).length := by
  let P := (order g).filter (fun l => decide (j≤l))
  have p : P=earlier j++[j] := by
    have r := order_parts j
    unfold P
    rw [r,List.filter_append,List.filter_cons]
    have a (k : Fin g) (u : k∈earlier j) : j<k := of_decide_eq_true (List.mem_filter.mp u).2
    have b (k : Fin g) (u : k∈later j) : k<j := of_decide_eq_true (List.mem_filter.mp u).2
    rw [List.filter_eq_self.mpr (fun k u => decide_eq_true (a _ u).le),
      List.filter_eq_nil_iff.mpr (fun k u => by simp [(b _ u).not_ge])]
    simp
  have sub : P.Sublist (earlier i) := by
    have f : P=(earlier i).filter (fun l => decide (j≤l)) := by
      unfold P earlier
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      simp;omega
    rw [f];exact List.filter_sublist
  have l := (sub.flatMap (band A W)).length_le
  rw [p,List.flatMap_append] at l
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,band,List.length_cons] at l
  simp only [left,List.length_append,List.length_singleton]
  unfold band at l ⊢
  omega

end Barrier.Lift

