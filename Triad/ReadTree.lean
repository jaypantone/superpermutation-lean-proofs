import Triad.ForcedTree

/-! Reading the schedule and the arbitrary-time inverse jointly.
The scripts and their lengths are not arguments to the equality
test on the two current states. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker

variable {α U : Type*} {s t : ℕ} {R : Rig α U s t}
  {K : Arity} {H n m i time time' : ℕ} {B : Latent} {f g : Log}
  {v z : ℕ → Virtual R.State Entry} {top : Box → Prop} {score : Box → ℕ}

theorem common_scan (a : Script K H n f) (b : Script K H m g)
    (c : Frozen score n f) (d : Frozen score m g) (ln : i≤n) (lm : i≤m) :
    Same f g i := by
  induction i with
  | zero => exact fun _ h => by omega
  | succ i ih =>
    have past := ih (by omega) (by omega)
    intro j l
    by_cases e : j=i
    · subst j
      exact same_settled (bare_next a b ln lm past) (a.legal _ ln) (b.legal _ lm) (c i ln) (d i lm)
    exact past _ (by omega)

theorem same_length (a : Script K H (n+1) f) (b : Script K H (m+1) g)
    (c : Frozen score (n+1) f) (d : Frozen score (m+1) g)
    (place : (f n).target=(g m).target) : n=m := by
  rcases lt_trichotomy n m with l|l|l
  · have eq := common_scan a b c d le_rfl (by omega) n (by omega)
    rw [eq] at place
    exact (b.toWalk.distinct l (by omega) place).elim
  · exact l
  have eq := common_scan a b c d (by omega) le_rfl m (by omega)
  rw [← eq] at place
  exact (a.toWalk.distinct l (by omega) place.symm).elim

theorem history.frozen (a : R.history K H top time B n f v) :
    Frozen (R.static.grade (v n).raw) n f :=
  (ordered_of a.2.2).frozen a.1 le_rfl

theorem history.same_script (a : R.history K H top time B (n+1) f v)
    (b : R.history K H top time' B (m+1) g z)
    (ct : time<64) (ct' : time'<64) (clk : (time+(n+1))%64=(time'+(m+1))%64)
    (place : (f n).target=(g m).target) (eq : (v (n+1)).raw=(z (m+1)).raw) :
    n=m ∧ time=time' ∧ Same f g (n+1) := by
  have c := a.frozen
  rw [eq] at c
  have l := same_length a.1 b.1 c b.frozen place
  exact ⟨l,by omega,common_scan a.1 b.1 c b.frozen le_rfl (by omega)⟩

theorem history.unique (a : R.history K H top time B n f v)
    (b : R.history K H top time B n g z) (cover : contains K H top)
    (eq : v n=z n) : v 0=z 0 := by
  have c := a.frozen
  rw [eq] at c
  have same := common_scan b.1 a.1 b.frozen c le_rfl le_rfl
  have o := (ordered_of b.2.2).change same (fun _ _ => rfl)
  have b' : R.history K H top time B n f z := ⟨a.1,b.2.1,o.online a.1⟩
  exact ((R.rig K f time B).laws K H).unique a.1.toWalk a.1.root
    ⟨(a.trace cover).cap,v,rfl,rfl,a.2.2⟩ ⟨(b'.trace cover).cap,z,rfl,eq.symm,b'.2.2⟩

theorem history.reconstruct (a : R.history K H top time B (n+1) f v)
    (b : R.history K H top time' B (m+1) g z) (cover : contains K H top)
    (ct : time<64) (ct' : time'<64) (clk : (time+(n+1))%64=(time'+(m+1))%64)
    (place : (f n).target=(g m).target) (eq : v (n+1)=z (m+1)) :
    n=m ∧ time=time' ∧ v 0=z 0 ∧ Same f g (n+1) ∧ ∀ j, j≤n+1 → v j=z j := by
  obtain ⟨l,e,_⟩ := a.same_script b ct ct' clk place (congrArg Virtual.raw eq)
  subst m
  subst time'
  have start := a.unique b cover eq
  exact ⟨rfl,rfl,start,a.forward b start le_rfl le_rfl⟩

end
end Barrier.Rig

