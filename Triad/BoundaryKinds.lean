import Triad.TailMark

/-! The cut between tree and final jobs, and the join back to the
root. Although both use the B kind, no legal tree job has the first
as its source or the second as its target. -/
namespace Barrier.Tail
open Timeline Timeline.Job Marker

structure Form where
  phase : Phase
  count : ℕ

def treeIn (p : Job) : Form := ⟨(p.toKind,p.toLevel),p.toCount⟩
def treeOut (p : Job) : Form := ⟨(p.fromKind,p.fromLevel),p.fromCount⟩
def seen (z : Tag Signature) : Form := ⟨z.face.phase,z.value.count⟩
def form (c : Config) (i x : ℕ) (l : Trit) : Form :=
  ⟨c.phases i,(c.mark i x l).count⟩

variable {c : Config} {p : Job} {K : Arity} {i x : ℕ} {l : Trit}

theorem source_split (a : Legal K c.H p) (k : c.K=K c.H)
    (b : i < length c.k) : treeOut p ≠ form c i x l := by
  intro eq
  have op : p.fromKind=kind c.k i := congrArg (fun z => z.phase.1) eq
  have h : p.fromLevel=c.H := congrArg (fun z => z.phase.2) eq
  have d := a.first
  have e := a.last
  have f := a.high
  have t := a.level
  have z : i=0 := by
    unfold kind fromKind at op
    split_ifs at op <;> omega
  have u : p.op=0 := by
    have := a.kind
    simp only [z,kind,true_or,ite_true] at op
    unfold fromKind at op
    unfold fromLevel at h
    split_ifs at op h <;> omega
  have r : p.d=c.H := by simpa [fromLevel,u] using h
  have n := a.child
  rw [r,← k] at n
  have w := congrArg Form.count eq
  have ct : p.a=c.K := by
    simpa [treeOut,fromCount,u,form,Config.mark,signature,commit,z] using w
  omega

theorem target_split (a : Legal K c.H p) :
    treeIn p ≠ form c (i+1) x l := by
  intro eq
  have op : p.toKind=kind c.k (i+1) := congrArg (fun z => z.phase.1) eq
  have h : p.toLevel=c.H := congrArg (fun z => z.phase.2) eq
  have d := a.first
  have e := a.last
  have f := a.high
  have t := a.level
  have z : i+1=length c.k := by
    by_contra ne
    simp [kind,ne] at op
    unfold toKind at op
    split_ifs at op <;> omega
  have u : p.op=3 := by
    have := a.kind
    simp only [kind,z,or_true,ite_true] at op
    unfold toKind at op
    unfold toLevel at h
    split_ifs at op h <;> omega
  have w := congrArg Form.count eq
  have no : ¬commit (i+1) := by unfold commit; unfold length at z; omega
  simp [treeIn,toCount,u,form,Config.mark,signature,no] at w

theorem recorded {B : Latent} {L : Lights} {a : Tag Signature} {t : ℕ}
    (u : c.Point i t x B L a) : seen a=form c i x (c.signal L) := by
  unfold seen form
  rw [u.phase,u.stored]

theorem exposed {enc : Phase → Ledger.Stream → Signature → Ledger.Stream}
    {a b : Tag Signature} {s t : Face} {u v} {r w}
    (move : Move enc a b s t u v r w)
    (inj : ∀ p i j x y, enc p i x=enc p j y → i=j ∧ x=y) :
    seen a=⟨s.phase,r.count⟩ ∧ seen b=⟨t.phase,w.count⟩ := by
  obtain ⟨_,p,_,q⟩ := move.uncopy inj
  simp [seen,p,q,move.phases]

end Barrier.Tail

