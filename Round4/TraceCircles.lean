import Round4.VirtualJumps
import Round4.TraceFrames

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision FiniteRoles BatchPrefixes Round4.RendererRanks
variable {k : Nat} {C : Type}

def atGap (g : Fin k) (A : Role k ≃ C) := reading ((List.finRange k).take g) ((List.finRange k).drop g) A

private theorem run_append (pre post : List (Fin k)) (A : Role k ≃ C) :
    FiniteRoles.execute (pre++post) A=FiniteRoles.execute post (FiniteRoles.execute pre A) := by
  induction pre generalizing A with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem first_circle (order : List (Fin k)) (sweep : order=List.finRange k ∨ order=(List.finRange k).reverse)
    (p : Nat) (lt : p<k) (A : Role k ≃ C) :
    ∃ (g : Fin k) (dir : Bool), (∀ i, decide (i∈order.take p)=raised g dir i) ∧
      (reading [] (List.finRange k) A).IsRotated (atGap g (FiniteRoles.execute (order.take p) A)) := by
  let slots := List.finRange k
  have nd := List.nodup_finRange k
  obtain ⟨eq,walk⟩|⟨eq,walk⟩ := prefix_circle slots order A nd sweep p
  · let g : Fin k := ⟨p,lt⟩
    refine ⟨g,false,?_,walk⟩; intro i; rw [eq]; apply decide_eq_decide.mpr
    rw [List.mem_take_iff_idxOf_lt (List.mem_finRange _)]; simp [slots,raised,g]; omega
  · by_cases z : p=0
    · subst p; exact ⟨⟨0,lt⟩,false,fun i => by simp [raised],by simpa only [atGap,List.take_zero,List.drop_zero,FiniteRoles.execute] using List.IsRotated.refl (reading [] (List.finRange k) A)⟩
    let g : Fin k := ⟨k-p,by omega⟩
    refine ⟨g,true,?_,?_⟩
    · intro i; rw [eq]; apply decide_eq_decide.mpr; rw [List.take_reverse,List.mem_reverse]
      let a := k-p
      have split := List.take_append_drop a slots
      have joined : (slots.take a++slots.drop a).Nodup := by rw [split]; exact nd
      have parts := (List.nodup_append.mp joined).2.2
      have member : i∈slots.take a++slots.drop a := by rw [split]; exact List.mem_finRange i
      have exclusive : i∈slots.drop a ↔ ¬i∈slots.take a :=
        ⟨fun hd ht => parts i ht i hd rfl,fun ht => (List.mem_append.mp member).resolve_left ht⟩
      rw [List.mem_take_iff_idxOf_lt (List.mem_finRange _)] at exclusive
      simpa [slots,a,g,show k-p≠0 by omega] using exclusive
    · simpa only [atGap,g,slots,List.drop_reverse,List.take_reverse,List.reverse_reverse,List.length_finRange] using walk

/-- The virtual gap and the cut mask are recovered together for the
same physical execution prefix, through any number of completed batches. -/
theorem trace_circle (batches : List (List (Fin k))) (sweeps : ∀ o∈batches, o=List.finRange k ∨ o=(List.finRange k).reverse)
    (hk : 0<k) (A : Role k ≃ C) (n : Nat) (hn : n<batches.flatten.length) :
    ∃ (g : Fin k) (dir : Bool), (∀ i, prefixPhases batches n i=raised g dir i) ∧
      (reading [] (List.finRange k) A).IsRotated (atGap g (FiniteRoles.execute (batches.flatten.take n) A)) := by
  induction batches generalizing A n with
  | nil => simp at hn
  | cons o rest ih =>
    have sweep := sweeps o (by simp)
    have perm : o.Perm (List.finRange k) := by rcases sweep with rfl|rfl <;> simp
    have len : o.length=k := by simpa using perm.length_eq
    have nd := perm.nodup_iff.mpr (List.nodup_finRange k)
    have once i : o.count i=1 := by rw [perm.count_eq]; exact List.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange i)
    by_cases first : n<k
    · obtain ⟨g,dir,bits,rotation⟩ := first_circle o sweep n first A
      have take : (o::rest).flatten.take n=o.take n := by rw [List.flatten_cons,List.take_append_of_le_length (by omega : n≤o.length)]
      refine ⟨g,dir,?_,take ▸ rotation⟩
      intro i; rw [← bits]; unfold prefixPhases; rw [take,Nat.div_eq_of_lt first]
      apply decide_eq_decide.mpr
      rw [(nd.sublist (List.take_sublist ..)).count]; split_ifs <;> simp_all
    · have split : n=o.length+(n-k) := by omega
      have take : (o::rest).flatten.take n=o++rest.flatten.take (n-k) := by
        conv_lhs => rw [List.flatten_cons,split,List.take_length_add_append]
      have enough := hn; rw [List.flatten_cons,List.length_append,len] at enough
      obtain ⟨g,dir,bits,rotation⟩ := ih (fun o' h => sweeps o' (List.mem_cons_of_mem _ h))
        (FiniteRoles.execute o A) (n-k) (by omega)
      refine ⟨g,dir,?_,?_⟩
      · intro i; rw [← bits]; unfold prefixPhases; apply decide_eq_decide.mpr
        have div : n/k=(n-k)/k+1 := by conv_lhs => rw [split,len]; exact Nat.add_div_left _ hk
        rw [take,List.count_append,once,div]; omega
      · rw [take,run_append]; exact (batch_circle _ o A (List.nodup_finRange k) sweep).trans rotation

end Round4.PeriodicRepair

