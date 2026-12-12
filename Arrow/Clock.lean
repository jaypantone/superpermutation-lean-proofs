import Arrow.Pace

variable [Wave.Plan]

namespace Arrow
open Finset Round4.PeriodicRepair PositiveParking Radius
variable {M r : ℕ} [NeZero M]

structure Clock (r M : ℕ) where
  phase : ℕ → ℕ
  jump : ∀ t, t<M → phase (t+1)=phase t+1 ∨ phase (t+1)=phase t+3
  first : phase 1=phase 0+1
  last : phase M=phase (M-1)+1
  cyclic : (phase M:ZMod r)=(phase 0:ZMod r)

/-- At a common height all lanes stay within a bounded interval
of their own translated reference trajectory. -/
def Follows (a : Pace r M) (u : ℕ) (p : Clock r M) :=
  ∀ t, t<M → ∀ i, i<a.count → a.start i≤t → t<a.start (i+1) →
    ∃ e : ℕ, e≤4*delays ∧ p.phase t = period*u+t+2*(i*delays)+e

def Avoids (flags : Finset (ZMod M × Flag)) (p : Clock r M) :=
  ∀ t, t<M → ∀ f : Flag, ((t:ZMod M),f)∈flags →
    ∀ h, h=p.phase t ∨ h=p.phase (t+1) →
      ((f.2+1:ℕ):ZMod r) ≠ (roleIndex f.1:ZMod r)+h

namespace Pace
variable (a : Pace r M)

omit [NeZero M] in
theorem stitch (F : ℕ → ℕ → ℕ) (same : ∀ i, F i (a.start (i+1))=F (i+1) (a.start (i+1))) :
    ∃ phase : ℕ → ℕ, ∀ i, i<a.count → ∀ t, a.start i≤t → t≤a.start (i+1) → phase t=F i t := by
  classical
  let part := fun t => if h : t<M then Classical.choose (a.inside t h) else a.count
  refine ⟨fun t => F (part t) t,?_⟩
  intro i hi t lo up
  have bound : t ≤ M := up.trans ((a.strict.monotone hi).trans_eq a.ends)
  have valid : a.start (part t)≤t ∧ t<a.start (part t+1) := by
    unfold part
    split
    · next h => exact (Classical.choose_spec (a.inside t h)).2
    · have : a.start a.count < a.start (a.count+1) := a.strict (Nat.lt_succ_self a.count)
      rw [a.ends] at *; omega
  have left := a.strict.lt_iff_lt.mp (lo.trans_lt valid.2)
  have right := a.strict.le_iff_le.mp (valid.1.trans up)
  by_cases eq : part t=i
  · exact congrArg (fun j => F j t) eq
  · have e : part t=i+1 := by omega
    have time : t=a.start (i+1) := le_antisymm up (by rw [← e]; exact valid.1)
    exact (congrArg (fun j => F j t) e).trans (by rw [time]; exact (same i).symm)

def motion (p L : ℕ → ℕ) (u i t : ℕ) :=
  period*u+t+2*(i*delays)+
    2*(p i+min (t-(a.start i+L i)) (delays+p (i+1)-p i))

theorem clockwork (p L : ℕ → ℕ) (u : ℕ)
    (limit : ∀ i, p i<delays) (wrap : p a.count=p 0) (div : r ∣ M)
    (gap : ∀ i, 0<L i ∧ L i+2*delays < width r) :
    ∃ c : Clock r M, Follows a u c ∧
      ∀ i, i<a.count → ∀ t, a.start i≤t → t≤a.start (i+1) → c.phase t=a.motion p L u i t := by
  have eqn (i : ℕ) :
      a.motion p L u i (a.start (i+1)) = a.motion p L u (i+1) (a.start (i+1)) := by
    have g := gap i
    have lo := (a.span i).1
    have l := limit i
    have l' := limit (i+1)
    unfold motion
    rw [Nat.succ_mul i delays]
    omega
  obtain ⟨f,ok⟩ := a.stitch _ eqn
  have base (i) (hi : i<a.count) :
      f (a.start i)=period*u+a.start i+2*(i*delays)+2*p i := by
    rw [ok i hi _ le_rfl (a.strict.monotone (Nat.le_succ i))]
    unfold motion; omega
  have zero := base 0 a.pos
  rw [a.zero] at zero
  have start (i) (hi : i<a.count) : f (a.start i+1)=f (a.start i)+1 := by
    rw [base i hi,ok i hi _ (Nat.le_succ _) (a.strict (Nat.lt_succ_self i))]
    have := (gap i).1
    unfold motion; omega
  have finish (i) (hi : i<a.count) :
      f (a.start (i+1))=f (a.start (i+1)-1)+1 ∧
      f (a.start (i+1))=period*u+a.start (i+1)+2*((i+1)*delays)+2*p (i+1) := by
    have g := gap i
    have lo := (a.span i).1
    have l := limit i
    have l' := limit (i+1)
    rw [ok i hi _ (by omega) le_rfl,ok i hi _ (by omega) (by omega)]
    unfold motion
    rw [Nat.succ_mul i delays]
    omega
  have hp := a.pos
  have endstep := finish (a.count-1) (by omega)
  rw [Nat.sub_add_cancel hp,a.ends,wrap] at endstep
  have jump : ∀ t, t<M → f (t+1)=f t+1 ∨ f (t+1)=f t+3 := by
    intro t ht
    obtain ⟨i,hi,lo,up⟩ := a.inside t ht
    rw [ok i hi _ (by omega) up,ok i hi _ lo up.le]
    unfold motion; omega
  have first : f 1=f 0+1 := by simpa [a.zero] using start 0 a.pos
  have cyclic : (f M:ZMod r)=(f 0:ZMod r) := by
    have d := (ZMod.natCast_eq_zero_iff M r).mpr div
    have c := (ZMod.natCast_eq_zero_iff a.count r).mpr a.multiple
    rw [endstep.2,zero]
    simp [Nat.cast_add,Nat.cast_mul,d,c]
  refine ⟨⟨f,jump,first,endstep.1,cyclic⟩,?_,ok⟩
  intro t ht i hi lo up
  change ∃ e, e ≤ 4*delays ∧ f t=_
  rw [ok i hi _ lo up.le]
  unfold motion
  refine ⟨_,?_,rfl⟩
  have := limit (i+1)
  have := limit i
  omega

end Pace
end Arrow
