import Triad.Header
import Triad.Location

/-! The source of a hypothetical rotation need not select the same
next action a priori. The header, the copies and the unchanged high
address fields suffice to place it at the same boundary. -/
namespace Barrier.Marker
noncomputable section
open Timeline Timeline.Job
open Ledger
abbrev Trit := Barrier.Digit

structure Signature where
  count : ℕ
  terminal : ℕ
  lamp : Trit

def faceAt (t : ℕ) (p : Place) : Face := ⟨t,p.kind,p.level⟩
def placeAt (p : Place) (i : ℕ) := if i=p.level then p.count else p.path i
def oldR (p : Job) := if p.op=3 then p.r else 0
def newR (p : Job) := if p.op=2 then p.r else 0

/-- Candidate u has the data permanently assigned to a section.
The unused part of the address of u is unrestricted. p is the job
entering the target, while r is the real job leaving the source. -/
structure Mark (enc : Phase → Stream → Signature → Stream) (x y : Tag Signature)
    (p r u : Job) (old new : Stream) (l k : Trit) (t : ℕ) : Prop where
  inject : ∀ p i j a b, enc p i a = enc p j b → i=j ∧ a=b
  first : x.face = faceAt x.face.time r.source
  last : y.face = faceAt y.face.time p.target
  source : x.value.count = r.fromCount
  target : y.value.count = p.toCount
  terminal : y.value.terminal = newR p
  motion : Move enc x y (faceAt t u.source) (faceAt (t+1) u.target)
    old new ⟨u.fromCount,oldR u,l⟩ ⟨u.toCount,newR u,k⟩
  unchanged : ∀ i, u.d ≤ i → (i=u.d → u.op≠3) → placeAt r.source i = placeAt p.target i

namespace Mark
variable {enc : Phase → Stream → Signature → Stream} {x y : Tag Signature} {p r u : Job}
  {old new : Stream} {l k : Trit} {t : ℕ} {K : Arity} {H : ℕ}
  (M : Mark enc x y p r u old new l k t)
include M

theorem fields : r.fromKind=u.fromKind ∧ r.fromLevel=u.fromLevel ∧ r.fromCount=u.fromCount ∧
    p.toKind=u.toKind ∧ p.toLevel=u.toLevel ∧ p.toCount=u.toCount ∧ newR p=newR u := by
  obtain ⟨a,b⟩ := M.motion.phases
  rw [M.first] at a
  rw [M.last] at b
  obtain ⟨_,xv,_,yv⟩ := M.motion.uncopy M.inject
  exact ⟨congrArg Prod.fst a,congrArg Prod.snd a,M.source.symm.trans (congrArg Signature.count xv),
    congrArg Prod.fst b,congrArg Prod.snd b,M.target.symm.trans (congrArg Signature.count yv),
    M.terminal.symm.trans (congrArg Signature.terminal yv)⟩

theorem role (a : Legal K H p) (b : Legal K H u) :
    p.op=u.op ∧ p.d=u.d ∧ p.a=u.a ∧ newR p=newR u := by
  obtain ⟨_,f,g,v,d,c,w⟩ := M.fields
  have := a.kind
  have := b.kind
  have := a.level
  have := b.level
  have op : p.op=u.op := by
    unfold toKind at v
    unfold toCount at c
    split_ifs at v c <;> omega
  have de : p.d=u.d := by
    unfold toLevel at d
    rw [op] at d
    split_ifs at d <;> omega
  refine ⟨op,de,?_,w⟩
  by_cases eq : u.op=1
  · have h := M.unchanged u.d le_rfl (by omega)
    have em : r.fromLevel=u.d := by simpa [fromLevel,eq] using f
    simp only [placeAt,Job.source,Job.target,em,g,toLevel,path,op,eq,de,
      ite_true,show ¬ u.d=u.d-1 by omega,ite_false,show u.d-1 < u.d by omega] at h
    have z : u.a=p.addr u.d := by simpa [fromCount,eq] using h
    simpa only [Job.a,de] using z.symm
  unfold toCount at c
  split_ifs at c <;> omega

theorem address (a : Legal K H p) (b : Legal K H u) :
    r.source=p.source := by
  obtain ⟨o,d,c,rt⟩ := M.role a b
  obtain ⟨fr,lr,m,_⟩ := M.fields
  have k : r.fromKind=p.fromKind := by rw [fr]; simp only [fromKind,o]
  have lev : r.fromLevel=p.fromLevel := by rw [lr]; simp only [fromLevel,o,d]
  have ct : r.fromCount=p.fromCount := by
    rw [m]
    simp only [newR,o] at rt
    simp only [fromCount,o,c]
    split_ifs at * <;> omega
  have pathEq : r.path r.fromLevel = p.path p.fromLevel := by
    funext i
    by_cases lo : p.fromLevel < i
    · have h : p.d ≤ i := by unfold fromLevel at lo; split_ifs at lo <;> omega
      have eq : i=p.d → p.op=2 := by unfold fromLevel at lo; split_ifs at lo <;> omega
      have z := M.unchanged i (by omega) (by omega)
      have high : p.toLevel ≤ p.d := by unfold toLevel; split <;> omega
      have old : r.fromLevel < i := by omega
      simp only [placeAt,Job.source,Job.target,ite_eq_right old.ne',path,ite_eq_left old] at z
      simp only [path,ite_eq_left old,ite_eq_left lo]
      rw [z]
      by_cases iu : i=p.toLevel
      · have e : i=p.d := by omega
        change (if i=p.toLevel then p.toCount else if p.toLevel < i then p.addr i else 0) = p.addr i
        rw [ite_eq_left iu]
        simp [toCount,eq e,e,Job.a]
      simp only [ite_eq_right iu,ite_eq_left (show p.toLevel < i by omega)]
    simp only [path,lev,ite_eq_right lo]
  unfold Job.source
  rw [pathEq,k,lev,ct]

end Mark
end
end Barrier.Marker


