import Round4.SameShapeRows
import Round4.CircleParity

namespace Round4.RendererRanks
open Round4.Catalogue Round4.PeriodicRepair CoefficientTwoPrecision
open FiniteRoles PhysicalJointStates MacroCatalogue
variable {d M r h : Nat} [NeZero M] {α : Type} [DecidableEq α]

/-- If two actual rows meet, all but one engine resident have both
the same name and the same height. At the virtual gaps the two cyclic
readings therefore coincide or differ by a single transposition. -/
theorem same_circle_rows (F G : Frame α d M) (raw : RawGeometry r h F.shape) (large : 3≤d+2)
    (nontrivial : (0:ZMod M)≠1) (odd : Odd (d+2+1)) (bg : G.bg=F.bg) (shape : G.shape=F.shape)
    (embed : Fin (d+3) ↪ α) (A B A₀ B₀ : Role (d+2) ≃ Fin (d+3))
    (labelsF : ∀ l, F.label l=embed (A (reverseRoles (d+2) l)))
    (labelsG : ∀ l, G.label l=embed (B (reverseRoles (d+2) l)))
    (g g' : Fin (d+2)) (dir dir' : Bool)
    (bitsF : ∀ i, F.phase i.rev=raised g dir i) (bitsG : ∀ i, G.phase i.rev=raised g' dir' i)
    (readF : (reading [] (List.finRange (d+2)) A₀).IsRotated (atGap g A))
    (readG : (reading [] (List.finRange (d+2)) B₀).IsRotated (atGap g' B))
    (mobile : A₀ none=B₀ none) (sign : Equiv.Perm.sign (circlePerm A₀)=Equiv.Perm.sign (circlePerm B₀))
    (eq : F.literal.IsRotated G.literal) : A₀=B₀ := by
  let j := (A.symm (B none)).getD 0
  have outside (i : Fin (d+2)) (ne : i≠j) : A (some i)=B (some i) ∧
      F.shift+(raised g dir i).toNat=G.shift+(raised g' dir' i).toNat := by
    have private_ : A (some i)≠B none := by
      intro hit; have key : A.symm (B none)=some i := A.symm_apply_eq.mpr hit.symm
      exact ne (by simp [j,key])
    obtain ⟨l,hit⟩ := B.surjective (A (some i))
    cases l with
    | none => exact False.elim (private_ hit.symm)
    | some l =>
      have match_ : ((reverseRoles (d+2)).trans A) (some i.rev)=((reverseRoles (d+2)).trans B) (some l.rev) := by simpa using hit.symm
      obtain ⟨slots,heights⟩ := matched_height F G raw large bg shape embed _ _ labelsF labelsG eq i.rev l.rev match_
      have sl : i=l := Fin.rev_injective slots
      subst l; exact ⟨hit.symm,by simpa only [bitsF,bitsG] using heights⟩
  have gaps := gaps_at_missing_slot dir dir' nontrivial (fun i ne => (outside i ne).2)
  have issue := missing_reading A B j g g' (fun i ne => (outside i ne).1) gaps
  apply parity_separates A₀ B₀ odd mobile sign (A none) (A (some j)) (A.injective.ne (by simp))
  exact (EqualOrSwap.trans (Or.inl readF) issue).trans (Or.inl readG.symm)

private theorem offset_rotation {C : Type} {k : Nat} (A : Role k ≃ C) (z : Nat) :
    (reading [] (List.finRange k) A).IsRotated
      (reading [] (List.finRange k) (FiniteRoles.execute (offsetWord k z) A)) := by
  induction z generalizing A with
  | zero => rfl
  | succ z ih =>
    have split : offsetWord k (z+1)=offsetWord k z++List.finRange k := by simp [offsetWord,List.replicate_succ']
    rw [split]
    have exec (l u : List (Fin k)) (B : Role k ≃ C) :
        FiniteRoles.execute (l++u) B=FiniteRoles.execute u (FiniteRoles.execute l B) := by
      induction l generalizing B with
      | nil => rfl
      | cons i l ih => exact ih _
    rw [exec]; exact (ih A).trans (batch_circle _ _ _ (List.nodup_finRange k) (Or.inl rfl))

/-- Produce the recovering gap and mask for the original, anchored
linearization, including the initial retained offset. -/
theorem program_circle {C : Type} (A : Role (d+2) ≃ C) (off : Nat) (p : List Macro) (proper : .parking true∉p)
    (n : Nat) (hn : n<(FiniteProgram.word (d+2) p).length) :
    ∃ (g : Fin (d+2)) (dir : Bool), (∀ i, BatchPrefixes.prefixPhases (FiniteProgram.batches (d+2) p) n i=raised g dir i) ∧
      (reading [] (List.finRange (d+2)) A).IsRotated (atGap g (FiniteRoles.execute ((FiniteProgram.word (d+2) p).take n)
        (FiniteRoles.execute (offsetWord (d+2) off) A))) := by
  obtain ⟨g,dir,phase,read⟩ := trace_circle _ (batch_orders p proper) (by omega : 0<d+2)
    (FiniteRoles.execute (offsetWord (d+2) off) A) n hn
  exact ⟨g,dir,phase,(offset_rotation A off).trans read⟩

end Round4.RendererRanks

