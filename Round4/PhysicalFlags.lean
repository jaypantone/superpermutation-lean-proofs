import Round4.RepairProgram

namespace Round4.PeriodicRepair
open PositiveParking CoefficientTwoPrecision.MacroCatalogue

private theorem token_after_macros (k : Nat) (program : List Macro) (p : Option Nat) :
    execute PositiveParking.star (programWord k program) p =
      execute PositiveParking.star (repeatWord (normalCount program) (List.range k)) p := by
  induction program generalizing p with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | normal =>
      simp only [programWord, List.flatMap_cons, macroWord, execute_append,
        normalCount, repeatWord]
      exact ih _
    | parking choice =>
      change execute PositiveParking.star
        ((macroWord k (.parking choice)) ++ programWord k rest) p = _
      rw [execute_append]
      simp only [macroWord, execute_reverse_cancel PositiveParking.star star_involutive]
      exact ih _

/-- If a flag falls between the first and last flags of a compiled
component, its real target prefix lies in the safe parking part. Earlier
repairs may have used any sequence of macros. Batch b executes k targets,
so t = batch*k + within gives the actual target index at that batch. -/
theorem safe_at_flag {k H : Nat} {w : Window k H} {a : IntervalRepair}
    (previous : List Macro) (valid : ValidRepair w (normalCount previous) a)
    {batch within : Nat} (hfirst : w.first ≤ batch) (hlast : batch ≤ w.last)
    (hwithin : within ≤ k) (b : Option Nat × Nat) (hb : b ∈ w.bad) (u : Nat) :
    let startPos := execute PositiveParking.star (repeatWord (H*u) (List.range k)) b.1
    execute PositiveParking.star ((programWord k previous) ++
      (programWord k a.program).take (batch*k + within)) startPos ≠ some b.2 := by
  let w0 := List.range k
  let park := w0 ++ w0.reverse
  have wordRep (n : Nat) (m : Macro) :
      programWord k (List.replicate n m) = repeatWord n (macroWord k m) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, programWord, List.flatMap_cons, repeatWord] at ih ⊢
      rw [ih]
  have words : programWord k a.program =
      repeatWord a.before w0 ++ repeatWord a.pairs park ++ repeatWord a.after_ w0 := by
    simp only [IntervalRepair.program, programWord, List.flatMap_append]
    change programWord k (List.replicate _ _) ++ programWord k (List.replicate _ _) ++
      programWord k (List.replicate _ _) = _
    rw [wordRep, wordRep, wordRep]; rfl
  have hhead : (repeatWord a.before w0).length = a.before*k := by simp [w0, length_repeatWord]
  have hpark : (repeatWord a.pairs park).length = (2*a.pairs)*k := by
    simp [park, w0, length_repeatWord]; ring
  have hbegin := Nat.mul_le_mul_right k (valid.starts.trans hfirst)
  have hend := Nat.mul_le_mul_right k (show batch+1 ≤ a.before+2*a.pairs by
    have := valid.coversLast; omega)
  let i := batch*k + within - a.before*k
  have hi : i ≤ (repeatWord a.pairs park).length := by
    rw [hpark]; dsimp [i]; rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hend; omega
  have htime : batch*k + within = (repeatWord a.before w0).length + i := by
    rw [hhead]; dsimp [i]; omega
  dsimp only
  rw [words, List.append_assoc, htime, List.take_length_add_append, List.take_append_of_le_length hi,
      execute_append, token_after_macros, execute_append]
  have combine (x y : Nat) (p : Option Nat) :
      execute PositiveParking.star (repeatWord y w0)
        (execute PositiveParking.star (repeatWord x w0) p) =
      execute PositiveParking.star (repeatWord (x+y) w0) p := by
    rw [repeatWord_add, execute_append]
  rw [combine, combine]
  simpa only [w0, park, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using valid.safe b hb u i

end Round4.PeriodicRepair
