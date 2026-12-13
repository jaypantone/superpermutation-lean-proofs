import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Finset.Card

/-! Decompose a finite list of directed edges into compatible
nonempty paths and cycles. A minimal list of pieces has no join
between two different pieces. -/
namespace Barrier.Paths
variable {E X : Type} {s t : E → X} {u v w : X} {L K : List E}

inductive Follows (s t : E → X) : X → List E → X → Prop
  | stay (x : X) : Follows s t x [] x
  | step (e : E) {L : List E} {w : X} (r : Follows s t (t e) L w) :
      Follows s t (s e) (e::L) w

theorem Follows.join (p : Follows s t u L v) (q : Follows s t v K w) :
    Follows s t u (L++K) w := by
  induction p with
  | stay => exact q
  | step e _ ih => exact .step e (ih q)

theorem Follows.empty (p : Follows s t u [] v) : u=v := by cases p; rfl

theorem Follows.first (p : Follows s t u L v) (h : L≠[]) : ∃ e∈L, s e=u := by
  cases p with
  | stay => contradiction
  | step e r => exact ⟨e,List.mem_cons_self,rfl⟩

theorem Follows.last (p : Follows s t u L v) (h : L≠[]) : ∃ e∈L, t e=v := by
  induction p with
  | stay => contradiction
  | @step e L w r ih =>
    by_cases z : L=[]
    · subst L
      exact ⟨_,List.mem_cons_self,r.empty⟩
    obtain ⟨k,f,g⟩ := ih z
    exact ⟨_,List.mem_cons_of_mem _ f,g⟩

structure Part (E X : Type) where
  a : X
  edges : List E
  b : X

namespace Part
variable {P Q : Part E X} {M : List (Part E X)}

def ok (s t : E → X) (P : Part E X) := P.edges≠[] ∧ Follows s t P.a P.edges P.b
def apart (P Q : Part E X) := P.b≠Q.a ∧ Q.b≠P.a
def merge (P Q : Part E X) : Part E X := ⟨P.a,P.edges++Q.edges,Q.b⟩

theorem join (p : P.ok s t) (q : Q.ok s t) (e : P.b=Q.a) : (P.merge Q).ok s t :=
  ⟨by simp [merge,p.1],p.2.join (by rw [e];exact q.2)⟩

theorem link (M : List (Part E X)) :
    M.Pairwise apart ∨ ∃ P Q K, M.Perm (P::Q::K) ∧ P.b=Q.a := by
  induction M with
  | nil => exact Or.inl .nil
  | cons P M ih =>
    rcases ih with h|⟨B,C,T,g,e⟩
    · by_cases c : ∀ Q∈M, P.apart Q
      · exact Or.inl (List.pairwise_cons.mpr ⟨c,h⟩)
      push Not at c
      obtain ⟨Q,m,u⟩ := c
      obtain ⟨l,r,rfl⟩ := List.append_of_mem m
      have p : (P::(l++Q::r)).Perm (P::Q::(l++r)) := List.perm_middle.cons P
      by_cases e : P.b=Q.a
      · exact Or.inr ⟨_,_,_,p,e⟩
      exact Or.inr ⟨_,_,_,p.trans (List.Perm.swap _ _ _),by
        by_contra t;exact u ⟨e,t⟩⟩
    exact Or.inr ⟨B,C,P::T,(g.cons P).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)),e⟩

theorem shorten {M : List (Part E X)} (h : ∀ p∈M, p.ok s t) :
    ∃ R : List (Part E X), (∀ p∈R, p.ok s t) ∧ R.Pairwise apart ∧
      (R.flatMap edges).Perm (M.flatMap edges) := by
  rcases link M with a|⟨P,Q,K,r,e⟩
  · exact ⟨_,h,a,.refl _⟩
  have q : ∀ p∈P::Q::K, p.ok s t := fun p m => h _ (r.mem_iff.mpr m)
  have legal : ∀ p∈(P.merge Q)::K, p.ok s t := by
    intro p m
    rcases List.mem_cons.mp m with rfl|v
    · exact join (q _ List.mem_cons_self) (q _ (by simp)) e
    exact q _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v))
  obtain ⟨R,w,d,u⟩ := shorten legal
  refine ⟨_,w,d,u.trans ?_⟩
  simpa [merge] using (r.symm.flatMap_right edges)
termination_by M.length
decreasing_by
  have := r.length_eq
  simp only [List.length_cons] at this ⊢
  omega

theorem split (s t : E → X) (L : List E) :
    ∃ M : List (Part E X), (∀ p∈M, p.ok s t) ∧ M.Pairwise apart ∧ (M.flatMap edges).Perm L := by
  let f : E → Part E X := fun e => ⟨s e,[e],t e⟩
  have v : ∀ p∈L.map f, p.ok s t := by
    intro p m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    exact ⟨by simp [f],.step e (.stay _)⟩
  obtain ⟨M,q,z,h⟩ := shorten v
  exact ⟨_,q,z,by simpa [f,List.flatMap_map,Function.comp_def] using h⟩

end Part
end Barrier.Paths

