import Triad.PathSum

/-! Both preservation of the path sum by prescribed requests and the
converse test for a hypothetical transfer. -/
namespace Barrier.Marker
noncomputable section
open Timeline Timeline.Job Finset Ledger
open scoped Classical

variable {H h : ℕ} {p r u : Job} {K : Arity} {L R : Lights} {M N l k : Trit}

theorem total_raised (_a : Legal K H p) (lo : p.d≤h) (hi : h≤H) (L : Lights) :
    total p H (raised L (whereAt p h)) = total p H L + 1 := by
  let d := if h=p.d then p.d+1 else h
  have mem : d ∈ Icc (p.d+1) (H+1) := by
    rw [mem_Icc]
    unfold d
    split <;> omega
  have one : ∀ i, raised L (whereAt p h) (lamp p i) =
      L (lamp p i) + if i=d then 1 else 0 := by
    intro i
    by_cases e : i=d
    · subst i
      simp [raised,whereAt,d]
    have u : lamp p i ≠ whereAt p h := fun q => e (congrArg Lamp.height q)
    simp [raised,u,e]
  simp only [total,one,sum_add_distrib,sum_ite_eq',ite_eq_left mem]

theorem preserves (a : Legal K H p) (lo : p.d≤h) (hi : h≤H)
    (pre : M + onPath p.source H L=0) :
    M - 1 + correction p.op (reads p.source K L) + onPath p.target H (raised L (whereAt p h)) = 0 := by
  have ne : lamp p p.d ≠ whereAt p h :=
    fun e => (higher p lo).ne (congrArg Lamp.height e)
  rw [path_source a] at pre
  rw [correction_eq (sign_lamp a L),path_target a,total_raised a lo hi,raised_elsewhere L ne]
  unfold correction
  calc
    _ = M + (total p H L + extraIn p.op (L (lamp p p.d))) := by abel
    _ = 0 := pre

variable {enc : Phase → Stream → Signature → Stream} {x y : Tag Signature}
  {old new : Stream} {t : ℕ}

theorem Mark.located (m : Mark enc x y p r u old new l k t)
    (a : Legal K H p) (b : Legal K H u) (stamp : x.value.lamp=reads r.source K L)
    (pre : M + onPath r.source H L=0) (post : N + onPath p.target H R=0)
    (up : R=raised L (whereAt u h)) (change : N=M-1+correction u.op l) :
    r.source=p.source ∧ p.box h=u.box h := by
  obtain ⟨op,d,child,rt⟩ := m.role a b
  have eq := m.address a b
  rw [eq] at stamp pre
  rw [path_source a,← add_assoc] at pre
  rw [path_target a,← add_assoc] at post
  have xv := (m.motion.uncopy m.inject).2.1
  have loc : (p.op=1 ∨ p.op=3) → l=L (lamp p p.d) := by
    intro z
    exact (congrArg Signature.lamp xv).symm.trans (stamp.trans (sign_lamp a L z))
  have step : Linked H p u h L R M N l := ⟨up,pre,post,change,loc⟩
  exact ⟨eq,step.correct_box op d child rt⟩

end
end Barrier.Marker

