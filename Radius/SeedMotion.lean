import Round4.ShapeDiscrepancy

/-! Perturbing a zero-sum seed. The small nonzero sum is a label that can
be recovered from the catalogue element alone. -/
namespace Radius
open Round4.Catalogue Finset Real
variable {d r M h : ℕ} [NeZero M] {q v : Shape (d+1) M}

/-- Perturbations of at most one in a single direction. -/
structure Nudge (q v : Shape (d+1) M) : Prop where
  anchor : v 0 = q 0
  last : v (Fin.last (d+1)) = q (Fin.last (d+1))
  small : ∀ i, (q i).val ≤ (v i).val ∧ (v i).val ≤ (q i).val+1
  mass : 8*bias v ≤ d+1

omit [NeZero M] in
private theorem change (mn : ∀ i, (q i).val ≤ (v i).val ∧ (v i).val ≤ (q i).val+1)
    (i : Fin (d+2)) : 0 ≤ displacement q v i ∧ displacement q v i ≤ 1 := by
  unfold displacement; have := mn i; omega

private theorem moved_scaled (sep : SeedSeparation r q) (roles : d+3=r) (step : Nudge q v)
    (i j) (ne : i ≠ j) (a : ZMod M) (choice : a=1 ∨ a = -((d+1:Nat):ZMod M))
    (e : ℤ) (he : |e| ≤ 2^68*(radial r:ℤ)) :
    a*(((v i).val:ZMod M)-(v j).val) ≠ e := by
  intro eq
  have u := change step.small i
  have w := change step.small j
  have big := radial_ge r
  obtain ⟨A,hA,cast⟩ : ∃ A : ℤ, |A|≤(r:ℤ) ∧ (A:ZMod M)=a := by
    rcases choice with rfl|rfl
    · exact ⟨1,by rw [abs_le]; omega,by simp⟩
    · exact ⟨-((d:ℤ)+1),by rw [abs_le]; omega,by simp⟩
  let δ := A*(displacement q v i-displacement q v j)
  have bd : |δ| ≤ (r:ℤ) := by
    dsimp [δ]; rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (show |displacement q v i-displacement q v j|≤1 by rw [abs_le]; omega)
      (abs_nonneg A)).trans (by simpa)
  apply sep.scaled i j ne a choice (e-δ) (by rw [abs_le] at bd he ⊢; omega)
  simp only [δ,displacement,Int.cast_sub,Int.cast_mul,Int.cast_natCast,cast]
  linear_combination eq

private theorem moved_zero (sep : SeedSeparation r q) (roles : d+3=r) (step : Nudge q v)
    (i j) (ne : i ≠ j) (e : ℤ) (he : |e| ≤ 6*((1000000*r:ℕ):ℤ)+20) :
    ((v j).val:ZMod M)-(v i).val ≠ e := by
  have big := radial_ge r
  push_cast at he
  simpa only [one_mul] using moved_scaled sep roles step j i ne.symm 1 (.inl rfl) e (by omega)

private theorem moved_separated (sep : SeedSeparation r q) (roles : d+3=r) (step : Nudge q v) :
    Separated (1000000*r) v := by
  intro a b c t ab ct e he eq
  by_contra no
  have nt : NontrivialDiff a b c t := fun ht => ht.elim (fun h => ab h.1) no
  let E := e-(displacement q v a-displacement q v b-(displacement q v c-displacement q v t))
  have matchE : ((q a).val:ZMod M)-(q b).val-((q c).val-(q t).val)=E := by
    simp only [E,displacement,Int.cast_sub,Int.cast_natCast]
    linear_combination eq
  have bound : |e-E| ≤ 2 := by
    rw [abs_le]; dsimp only [E]; have := change step.small a; have := change step.small b
    have := change step.small c; have := change step.small t; omega
  rw [abs_le] at bound
  rcases he with he | ⟨⟨rfl,ht⟩,he⟩
  · exact he.elim
  rcases ht with ht|ht|ht
  · subst t
    apply moved_zero sep roles step c a (fun h => no ⟨h.symm,rfl⟩) e he
    linear_combination eq
  · subst t
    push_cast at he
    exact sep.double _ _ nt _ (by rw [abs_le] at he ⊢; omega) matchE
  · subst c
    apply moved_zero sep roles step 0 t (fun h => no ⟨rfl,h⟩) e he
    linear_combination eq

private theorem moved_clean (raw : SeedGeometry r h q) (step : Nudge q v) : ¬Exceptional h v := by
  rintro ⟨j,i,succ,gap,e,lo,hi,eq⟩
  apply raw.clean
  have g1 := step.small j.succ
  have g2 := step.small i
  let E := e-displacement q v j.castSucc-((d:ℤ)+2)*displacement q v j.succ
  have lim : 0 ≤ e-E ∧ e-E ≤ (d:ℤ)+3 := by
    have c := change step.small j.castSucc
    have s := change step.small j.succ
    dsimp [E]
    rcases (show displacement q v j.succ=0 ∨ displacement q v j.succ=1 by omega) with u|u <;>
      rw [u] <;> simp only [mul_zero,mul_one] <;> omega
  refine ⟨j,i,succ,by omega,E,by omega,by omega,?_⟩
  simp only [E,displacement,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_ofNat]
  push_cast at eq ⊢
  linear_combination eq

private theorem moved_margins (raw : SeedGeometry r h q) (roles : d+3=r) (step : Nudge q v)
    (i) (nz : i ≠ 0) :
    7 < (v i).val % (1000000*r) ∧
    (v i).val % (1000000*r)+7 < 1000000*r ∧ (v i).val+7 < M := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero nz
  obtain ⟨m1,m2,m3⟩ := raw.margins j
  obtain ⟨u,w⟩ := step.small j.succ
  rcases (show (v j.succ).val=(q j.succ).val ∨ (v j.succ).val=(q j.succ).val+1 by omega) with e|e
  · rw [e]; omega
  · rw [e,Nat.add_mod, Nat.mod_eq_of_lt (show 1<1000000*r by omega)]
    rw [Nat.mod_eq_of_lt (show (q j.succ).val%(1000000*r)+1<1000000*r by omega)]
    omega

private theorem moved_pins (sep : SeedSeparation r q) (step : Nudge q v) : Centered 20 v := by
  obtain ⟨pos,ne,clear⟩ := sep.narrow
  refine ⟨pos,ne,?_⟩
  intro p b c t nt e he eq
  let E := e-(displacement q v (pos p)-displacement q v b-(displacement q v c-displacement q v t))
  apply clear p b c t nt E
  · rw [abs_le] at he ⊢; dsimp only [E]
    have := change step.small (pos p); have := change step.small b
    have := change step.small c; have := change step.small t; omega
  simp only [E,displacement,Int.cast_sub,Int.cast_natCast]
  linear_combination eq

theorem moved_raw (raw : SeedGeometry r h q) (roles : d+3=r) (step : Nudge q v) :
    RawGeometry r h v := by
  have sorted : StrictMono v := by
    intro i j ij
    have main : (q i).val < (q j).val := raw.sorted ij
    have far : (q i).val+1 < (q j).val := by
      by_contra! close
      apply raw.sep.scaled j i ij.ne' 1 (.inl rfl) ((q j).val-(q i).val:ℤ)
      · have big := radial_ge r
        rw [abs_le]; omega
      · simp
    have := step.small i; have := step.small j
    change (v i).val < (v j).val; omega
  have cap : 30*r≤h := by
    have t := raw.smallGaps 0
    have u : (q (0 : Fin (d+1)).castSucc).val < (q (0 : Fin (d+1)).succ).val :=
      raw.sorted Fin.castSucc_lt_succ
    omega
  have small (i : Fin (d+1)) : (v i.succ).val-(v i.castSucc).val ≤ h-29*r := by
    have := raw.smallGaps i; have := step.small i.succ; have := step.small i.castSucc; omega
  have wrap : h ≤ M-(v (Fin.last (d+1))).val ∧ M-(v (Fin.last (d+1))).val ≤ 2*h := by
    rw [step.last]; exact raw.wrapRange
  have zero := moved_zero raw.sep roles step
  have code := codingShape_of_raw_tests v sorted (step.anchor.trans raw.anchor) step.mass wrap.1
    (by simpa only [show d+1+2=r by omega] using small) (by omega) zero
    (moved_separated raw.sep roles step) (by omega) (moved_margins raw roles step) (moved_clean raw step)
  exact ⟨code,sorted,wrap,small,zero,moved_scaled raw.sep roles step,moved_pins raw.sep step⟩

end Radius
