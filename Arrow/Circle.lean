import Round4.CircleParity
import Arrow.Action

namespace Arrow
open Round4.PeriodicRepair CoefficientTwoPrecision FiniteRoles Equiv
variable {k : ℕ}

/-- A translation is even on a circle of odd size. -/
theorem translation_sign (odd : Odd (k+1)) (e : ZMod (k+1)) :
    Perm.sign (Equiv.addRight e)=1 := by
  have powers (n : ℕ) (x : ZMod (k+1)) :
      ((Equiv.addRight e : Perm (ZMod (k+1)))^n) x = x+n*e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply,ih]
      simp [add_mul,add_assoc]
  have cyc : (Equiv.addRight e : Perm (ZMod (k+1)))^(k+1)=1 := by
    ext1 x
    rw [powers,ZMod.natCast_self,zero_mul,add_zero]; rfl
  have val := congrArg Perm.sign cyc
  rw [map_pow,map_one] at val
  rcases Int.units_eq_one_or _ with yes|no
  · exact yes
  · rw [no,odd.neg_one_pow] at val; norm_num at val

theorem agree {X : Type} [Fintype X] [DecidableEq X] (π σ : Perm X) (x y : X) (ne : x≠y)
    (parity : Perm.sign π=Perm.sign σ)
    (ok : ∀ z, z≠x → z≠y → π z=σ z) : π=σ := by
  have inside (u) (hu : u=x ∨ u=y) : π u=σ x ∨ π u=σ y := by
    obtain ⟨v,e⟩ := σ.surjective (π u)
    by_cases a : v=x
    · exact Or.inl (by rw [← e,a])
    by_cases b : v=y
    · exact Or.inr (by rw [← e,b])
    have hit := π.injective ((ok v a b).trans e)
    exact False.elim (hu.elim (fun h => a (hit.trans h)) (fun h => b (hit.trans h)))
  have xy := inside x (Or.inl rfl)
  have yx := inside y (Or.inr rfl)
  have dis := π.injective.ne ne
  rcases xy with hx|hx
  · have hy := yx.resolve_left (fun h => dis (hx.trans h.symm))
    ext1 z
    by_cases a : z=x
    · exact a ▸ hx
    by_cases b : z=y
    · exact b ▸ hy
    exact ok z a b
  · have hy := yx.resolve_right (fun h => dis (hx.trans h.symm))
    have eq : π=(Equiv.swap x y).trans σ := by
      ext1 z
      by_cases a : z=x
      · simpa [a] using hx
      by_cases b : z=y
      · simpa [b] using hy
      simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a b] using ok z a b
    rw [eq,Perm.sign_trans,Perm.sign_swap ne] at parity
    have bad : (-1:ℤˣ)=1 := mul_left_cancel (parity.trans (mul_one _).symm)
    norm_num at bad

theorem anchored (A B : Role k ≃ Fin (k+1)) (odd : Odd (k+1))
    (head : A none=B none) (parity : Perm.sign (circlePerm A)=Perm.sign (circlePerm B))
    (e : ZMod (k+1)) (x y : Fin (k+1)) (ne : x≠y)
    (ok : ∀ a, a≠x → a≠y → pos A a=pos B a+e) : A=B ∧ e=0 := by
  let π := (circlePerm A).symm
  let add : Perm (Fin (k+1)) := (Equiv.addRight e : Perm (ZMod (k+1)))
  let σ := (circlePerm B).symm.trans add
  have sign : Perm.sign π=Perm.sign σ := by
    unfold π σ
    have good : Perm.sign (add : Perm (Fin (k+1)))=1 := translation_sign odd e
    rw [Perm.sign_trans,good,one_mul,Perm.sign_symm,Perm.sign_symm,parity]
  have eq : ∀ a, pos A a=pos B a+e := fun a => DFunLike.congr_fun (agree π σ x y ne sign ok) a
  have zero := eq (A none)
  rw [pos,Equiv.symm_apply_apply,head,pos,Equiv.symm_apply_apply] at zero
  have hz : e=0 := by simpa using zero.symm
  refine ⟨?_,hz⟩
  ext1 i
  apply pos_inj A
  rw [eq (B i),hz,add_zero]
  simp [pos]

end Arrow
