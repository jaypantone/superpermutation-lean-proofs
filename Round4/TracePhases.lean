import Round4.PhysicalDecoding
import Quantitative.CanonicalRowState
import Quantitative.FiniteProgram

namespace Round4.RendererRanks
open Round4.Catalogue CoefficientTwoPrecision BatchPrefixes MacroCatalogue

/-- In a program containing normal batches and ordinary parking pairs,
every batch is a complete ascending or descending list of engine slots. -/
theorem batch_orders {k : Nat} (p : List Macro) (proper : .parking true∉p)
    (order : List (Fin k)) (mem : order∈FiniteProgram.batches k p) :
    order=List.finRange k ∨ order=(List.finRange k).reverse := by
  obtain ⟨ins,hi,hm⟩ := List.mem_flatMap.mp mem
  cases ins with
  | normal => exact Or.inl (by simpa [FiniteProgram.macroBatches] using hm)
  | parking b =>
    cases b
    · simpa [FiniteProgram.macroBatches,FiniteProgram.finiteMenu] using hm
    · exact False.elim (proper hi)

/-- At a proper trace prefix only the current batch contributes the
binary mask. Completed batches all contribute the same translation. -/
theorem phase_in_batch {k : Nat} (hk : 0<k) (batches : List (List (Fin k))) (n : Nat)
    (ok : ∀ o∈batches, o.Perm (List.finRange k)) (hn : n<batches.flatten.length) :
    ∃ o∈batches, ∃ a<k, ∀ i, prefixPhases batches n i=decide (i∈o.take a) := by
  induction batches generalizing n with
  | nil => simp at hn
  | cons o rest ih =>
    have perm := ok o (by simp)
    have len : o.length=k := by simpa using perm.length_eq
    have once i : o.count i=1 := by rw [perm.count_eq]; exact List.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange i)
    by_cases first : n<k
    · refine ⟨o,by simp,n,first,fun i => ?_⟩
      unfold prefixPhases; rw [List.flatten_cons,List.take_append_of_le_length (by omega : n≤o.length),Nat.div_eq_of_lt first]
      apply decide_eq_decide.mpr
      rw [((perm.nodup_iff.mpr (List.nodup_finRange k)).sublist (List.take_sublist ..)).count]
      split_ifs <;> simp_all
    · have tail := fun o' (ho : o'∈rest) => ok o' (List.mem_cons_of_mem _ ho)
      have lenAll := hn; rw [List.flatten_cons,List.length_append,len] at lenAll
      obtain ⟨o',mem,a,lt,ph⟩ := ih (n-k) tail (by omega)
      refine ⟨o',List.mem_cons_of_mem _ mem,a,lt,fun i => ?_⟩
      rw [← ph]; unfold prefixPhases; apply decide_eq_decide.mpr
      have split : n=o.length+(n-k) := by omega
      have div : n/k=(n-k)/k+1 := by conv_lhs => rw [split,len]; exact Nat.add_div_left _ hk
      rw [List.flatten_cons,show ((o++rest.flatten).take n) = o++rest.flatten.take (n-k) by
        conv_lhs => rw [split,List.take_length_add_append],List.count_append,once,div]; omega

theorem trace_sweep {d : Nat} (p : List Macro) (ok : .parking true∉p) (n : Nat)
    (hn : n<(FiniteProgram.word (d+2) p).length) :
    SweepMask (fun i => prefixPhases (FiniteProgram.batches (d+2) p) n i.rev) := by
  obtain ⟨o,mem,a,lt,phase⟩ := phase_in_batch (by omega : 0<d+2) _ n (FiniteProgram.batches_orders _ _) hn
  obtain asc|desc := batch_orders p ok o mem
  all_goals
    by_cases zero : a=0
    · refine ⟨none,fun i => ?_⟩; simp [bitShift,phase,zero,Prefix.mask]
  · let last : Fin (d+1) := ⟨a-1,by omega⟩
    refine ⟨some (true,last),?_⟩
    have one (i : Fin (d+2)) : prefixPhases (FiniteProgram.batches (d+2) p) n i.rev=Prefix.mask (some (true,last)) i := by
      rw [phase,asc]; apply decide_eq_decide.mpr
      rw [List.mem_take_iff_idxOf_lt (List.mem_finRange _)]
      simp [Prefix.mask,last,Fin.val_rev]; omega
    intro i; simp only [bitShift,one]
  · let last : Fin (d+1) := ⟨a-1,by omega⟩
    refine ⟨some (false,last),?_⟩
    have one (i : Fin (d+2)) : prefixPhases (FiniteProgram.batches (d+2) p) n i.rev=Prefix.mask (some (false,last)) i := by
      rw [phase,desc]; apply decide_eq_decide.mpr
      have mapEq : (List.finRange (d+2)).reverse.map Fin.val=(List.range (d+2)).reverse := by rw [List.map_reverse,NormalContour.map_finRange_val]
      have eq : i.rev∈(List.finRange (d+2)).reverse.take a ↔ i.rev.val∈(sweepOrder (d+2) true).take a := by
        change _ ↔ i.rev.val∈(List.range (d+2)).reverse.take a
        rw [← mapEq,← List.map_take]; constructor
        · exact List.mem_map_of_mem
        · intro h; obtain ⟨j,mem,eq⟩ := List.mem_map.mp h
          exact Fin.val_injective eq ▸ mem
      rw [eq,sweep_mem]; simp [Prefix.mask,last,Fin.val_rev]; omega
    intro i; simp only [bitShift,one]

end Round4.RendererRanks

