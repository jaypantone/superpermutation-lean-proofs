import Triad.Travel

/-! A sweep uses distinct exit gaps in strictly increasing order.
Within a sweep the outside occupancies and priority mask stay fixed.
An unissued first turn on an open path is harmless. -/
namespace Barrier.Lift
noncomputable section
open Passage Tracks Gap Finset
open scoped Classical

variable {α : Type} {β : ℕ → Type} {g i : ℕ} {o : α} {M : Mask g}
  {F : Fleet α β} {R : Relays β g} {L : List (Trip α g)} {T : Trip α g}

structure Batch (F : Fleet α β) (R : Relays β g) (o : α) (i : ℕ) (M : Mask g)
    (L : List (Trip α g)) : Prop where
  all : ∀ T∈L, Granted F R o T i M
  fixed : ∀ T∈L, ∀ S∈L, F.load i T.W=F.load i S.W
  order : L.Pairwise (fun T S => T.j<S.j)
  links : L.IsChain (fun T S => T.j=S.i)

theorem nowrap (e : (T::L).Pairwise (fun T S => T.j<S.j))
    (w : (T::L).IsChain (fun T S => T.j=S.i)) : wraps L=0 := by
  induction L generalizing T with
  | nil => rfl
  | cons S L ih =>
    obtain ⟨p,d⟩ := List.pairwise_cons.mp e
    obtain ⟨k,b⟩ := List.isChain_cons_cons.mp w
    have a : S.i<S.j := by rw [←k]; exact p _ List.mem_cons_self
    rw [show wraps (S::L)=S.wrap+wraps L by simp [wraps],
      ih d b,Trip.wrap,ite_eq_right a.not_gt]

theorem Batch.wrap (h : Batch F R o i M L) : wraps L≤1 := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons T L =>
    rw [show wraps (T::L)=T.wrap+wraps L by simp [wraps],nowrap h.order h.links,Trip.wrap]
    split <;> decide

theorem Batch.once (h : Batch F R o i M L) : (L.map Trip.j).Nodup :=
  List.pairwise_map.mpr (h.order.imp (fun e => e.ne))

theorem Batch.toll (h : Batch F R o i M L) : (L.map (fun T => T.toPair.r.length)).sum ≤ i+1 := by
  by_cases z : L=[]
  · subst L; simp
  obtain ⟨T,e⟩ := List.exists_mem_of_ne_nil L z
  let S := (L.map Trip.j).toFinset
  have b : ∀ j∈S, M j=0 := by
    intro j u
    obtain ⟨t,f,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
    exact R.clear _ _ _ _ _ _ (h.all _ f).runs
  have w := (h.all _ e).wins.cost S b
  unfold S at w
  rw [List.sum_toFinset _ h.once,List.map_map] at w
  refine le_trans (List.sum_le_sum ?_) w
  intro t m
  rw [Function.comp_apply,h.fixed _ e _ m]
  exact Fleet.load_at (h.all _ m).valid

theorem Batch.bill (h : Batch F R o i M L) : charge L≤2*L.length+2*(i+1) := by
  unfold charge Trip.fee
  rw [List.sum_map_mul_left,List.sum_map_add,List.map_const',List.sum_replicate,smul_eq_mul]
  have := h.toll
  omega

end
end Barrier.Lift

