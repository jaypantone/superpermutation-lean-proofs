import Triad.Fleet
import Mathlib.Data.List.Permutation

/-! Ordinary circular orders counted with their distinguished
anchor. The number of gaps need not divide the circumference. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Assemble Finset
variable {α : Type} {a D : List α} {o : α} {G : α→Bool} {g : ℕ}

def orders (a : List α) (o : α) :=
  ((a.erase o).permutations.map (List.cons o)).toFinset

theorem orders_card (n : a.Nodup) (e : o∈a) : (orders a o).card=volume a.length := by
  rw [orders,List.toFinset_card_of_nodup (List.Nodup.map (fun _ _ e => (List.cons.inj e).2)
    (List.nodup_permutations _ (n.erase _))),List.length_map,List.length_permutations,
    List.length_erase_of_mem e]
  rfl

theorem mem_orders (e : o∈a) : D∈orders a o ↔ rooted o D ∧ D.Perm a := by
  rw [orders,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨rooted.cons _ _,((List.mem_permutations.mp h).cons o).trans
      (List.perm_cons_erase e).symm⟩
  rintro ⟨⟨s,rfl⟩,p⟩
  exact ⟨s,List.mem_permutations.mpr (p.trans (List.perm_cons_erase e)).cons_inv,rfl⟩

def Begins (G : α→Bool) (D : List α) := D=[] ∨ ∃ y t, D=y::t ∧ G y=true

theorem partition_at (G : α→Bool) (D : List α) :
    ∃ u v, D=u++v ∧ u.filter G=[] ∧ Begins G v := by
  induction D with
  | nil => exact ⟨[],[],rfl,rfl,.inl rfl⟩
  | cons x D ih =>
    by_cases b : G x=true
    · exact ⟨[],_,rfl,rfl,.inr ⟨_,_,rfl,b⟩⟩
    obtain ⟨u,v,h,t,r⟩ := ih
    exact ⟨x::u,v,by rw [h];rfl,by rw [List.filter_cons_of_neg b,t],r⟩

theorem break_order (o : α) (D : List α) (L : List (Fin g)) (n : L.Nodup)
    (b : Begins G D) (c : (D.filter G).length=L.length) :
    ∃ A W, D=L.flatMap (band A W) ∧
      ∀ i∈L, G (A i)=true ∧ (W i).filter G=[] := by
  induction L generalizing D with
  | nil =>
    rcases b with rfl|⟨y,t,rfl,u⟩
    · exact ⟨fun _ => o,fun _ => [],rfl,by simp⟩
    simp [u] at c
  | cons i L ih =>
    rcases b with rfl|⟨y,t,rfl,u⟩
    · simp at c
    obtain ⟨p,v,rfl,d,f⟩ := partition_at G t
    simp [u,d] at c
    obtain ⟨r,k⟩ := List.nodup_cons.mp n
    obtain ⟨A,W,h,z⟩ := ih v k f c
    let B := Function.update A i y
    let Z := Function.update W i p
    have m (j : Fin g) (e : j∈L) : B j=A j ∧ Z j=W j := by
      have q : j≠i := by rintro rfl; contradiction
      exact ⟨Function.update_of_ne q _ _,Function.update_of_ne q _ _⟩
    refine ⟨B,Z,?_,?_⟩
    · have s : L.flatMap (band B Z)=L.flatMap (band A W) :=
        List.flatMap_congr fun j e => by rw [band,band,(m j e).1,(m j e).2]
      rw [List.flatMap_cons,s,← h]
      simp [band,B,Z]
    intro j e
    rcases List.mem_cons.mp e with rfl|t
    · simp [B,Z,u,d]
    rw [(m j t).1,(m j t).2]
    exact z _ t

theorem decode (e : o∈a) (p : D∈orders a o) (b : G o=true) (c : (a.filter G).length=g) :
    ∃ (A : Plan α g) (W : Gaps α g), D=word A W ∧ Clean G A W := by
  obtain ⟨⟨u,rfl⟩,q⟩ := (mem_orders e).mp p
  obtain ⟨A,W,h,z⟩ := break_order o _ _ (order_once g) (G:=G)
    (.inr ⟨_,_,rfl,b⟩) (by rw [(q.filter G).length_eq,c];simp [order])
  refine ⟨A,W,h,fun i => (z _ (order_all i)).1,fun i x r => ?_⟩
  exact Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp (z _ (order_all i)).2 x r)

end
end Barrier.Lift

