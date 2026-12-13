import Triad.Reading

/-! Complete cycles with no short chunk, or with exactly one, cut at
that short chunk. Equality of marked cuts is literal. -/
namespace Barrier.Lap
open Hooks

variable {α : Type} {u v : List α} {x y : U} {q r : Packet α}

def Sparse (q : Packet α) := ∀ c ∈ q, 2 ≤ c.1.length
def Close (q : Packet α) := ∃ v x t, q=(v,x)::t ∧ v.length<2 ∧ Sparse t

theorem Sparse.rotate (a : Sparse q) (e : List.IsRotated (emit q) (emit r)) : Sparse r := by
  obtain ⟨p,t,rfl,rfl⟩ := rotated e
  intro c k
  exact a c (List.mem_append.mpr (List.mem_append.mp k).symm)

theorem Close.not_sparse (a : Close q) : ¬Sparse q := by
  obtain ⟨v,x,t,rfl,l,_⟩ := a
  exact fun h => l.not_ge (h _ List.mem_cons_self)

theorem Close.prefix (c : Close (q++r)) (h : q≠[]) : Sparse r := by
  obtain ⟨v,x,t,e,_,s⟩ := c
  cases q with
  | nil => contradiction
  | cons a q =>
    have g := (List.cons.inj e).2
    rw [← g] at s
    exact fun _ m => s _ (List.mem_append_right _ m)

theorem Close.unique (c : Close q) (d : Close r) (h : List.IsRotated (emit q) (emit r)) :
    q=r := by
  obtain ⟨a,b,rfl,rfl⟩ := rotated h
  by_cases e : a=[]
  · rw [e,List.nil_append,List.append_nil]
  by_cases f : b=[]
  · rw [f,List.nil_append,List.append_nil]
  exfalso
  apply c.not_sparse
  intro t m
  exact (List.mem_append.mp m).elim (d.prefix f t) (c.prefix e t)

theorem split_last {β : Type} {a b : List β} {x y : β}
    (e : a++[x]=b++[y]) : a=b ∧ x=y := by
  have z := congrArg List.length e
  simp only [List.length_append,List.length_singleton] at z
  obtain ⟨p,h⟩ := List.append_inj e (by omega)
  exact ⟨p,(List.cons.inj h).1⟩

theorem cut_at (ne : x∉names q)
    (h : List.IsRotated (emit (q++[(u,x)])) (emit (r++[(v,x)]))) :
    q=r ∧ u=v := by
  obtain ⟨a,b,e,d⟩ := rotated h
  suffices q++[(u,x)]=r++[(v,x)] from
    ⟨(split_last this).1,(Prod.mk.inj (split_last this).2).1⟩
  rw [e,d]
  induction a using List.reverseRecOn with
  | nil => simp
  | append_singleton a t _ =>
    rw [← List.append_assoc] at d
    have g := (split_last d).2
    subst t
    induction b using List.reverseRecOn with
    | nil => simp
    | append_singleton b t _ =>
      rw [← List.append_assoc] at e
      have k := (split_last e).1
      exact (ne (by rw [k];simp [names])).elim

end Barrier.Lap

