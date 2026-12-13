import Triad.CutWindow

/-! Locations of tree cuts. We deliberately drop the extra terminal
stored on W. Even this smaller location identifies a cut, because an
interior location determines its incoming occurrence in logical order. -/
namespace Barrier.Timeline
open Job

structure Place where
  kind : ℕ
  level : ℕ
  count : ℕ
  path : ℕ → ℕ

namespace Job

def path (p : Job) (d : ℕ) := fun i => if d < i then p.addr i else 0
def fromLevel (p : Job) := if p.op=2 then p.d-1 else p.d
def toLevel (p : Job) := if p.op=1 then p.d-1 else p.d
def fromKind (p : Job) := if p.op=1 then 1 else if p.op=3 then 2 else 0
def toKind (p : Job) := if p.op=0 then 1 else if p.op=2 then 2 else 0
def fromCount (p : Job) := if p.op=2 then p.r else p.a
def toCount (p : Job) := if p.op=1 then 0 else if p.op=3 then p.a+1 else p.a

def source (p : Job) : Place :=
  ⟨p.fromKind,p.fromLevel,p.fromCount,p.path p.fromLevel⟩
def target (p : Job) : Place :=
  ⟨p.toKind,p.toLevel,p.toCount,p.path p.toLevel⟩

variable {K : Arity} {H : ℕ} {p q : Job}

theorem Next.joined (e : Next K p q) (l : Legal K H p) : p.target=q.source := by
  have r := e.rule
  have := l.level
  unfold Rule at r
  have k : p.toKind=q.fromKind := by unfold toKind fromKind; split_ifs <;> omega
  have d : p.toLevel=q.fromLevel := by unfold toLevel fromLevel; split_ifs <;> omega
  have c : p.toCount=q.fromCount := by unfold toCount fromCount; split_ifs <;> omega
  have addr : p.path p.toLevel = q.path q.fromLevel := by
    rw [d]
    funext i
    unfold path
    split
    · next lt =>
        by_cases eq : q.op=2
        · have t : q.d-1 < i := by simpa [fromLevel,eq] using lt
          by_cases hi : p.d < i ∨ q.d < i
          · exact e.above _ hi
          have pi : p.d=i := by omega
          have qi : q.d=i := by omega
          have a : p.a=q.a := by omega
          simpa only [Job.a,pi,qi] using a
        have t : q.d < i := by simpa [fromLevel,eq] using lt
        exact e.above _ (Or.inr t)
    · rfl
  unfold target source
  rw [addr,k,d,c]

theorem target_info (l : Legal K H p) (m : Legal K H q) (e : p.target=q.target) :
    p.op=q.op ∧ p.d=q.d ∧ p.a=q.a := by
  have k : p.toKind=q.toKind := congrArg Place.kind e
  have d : p.toLevel=q.toLevel := congrArg Place.level e
  have c : p.toCount=q.toCount := congrArg Place.count e
  have := l.kind
  have := m.kind
  have := l.level
  have := m.level
  have op : p.op=q.op := by
    unfold toKind at k
    unfold toCount at c
    split_ifs at k c <;> omega
  have de : p.d=q.d := by
    unfold toLevel at d
    rw [op] at d
    split_ifs at d <;> omega
  refine ⟨op,de,?_⟩
  by_cases isC : p.op=1
  · have a := congrFun (congrArg Place.path e) p.d
    simp only [target,path,toLevel,← op,isC,← de,ite_true,
      ite_eq_left (show p.d-1<p.d by omega)] at a
    simpa only [Job.a,← de] using a
  unfold toCount at c
  split_ifs at c <;> omega

theorem target_home (l : Legal K H p) (m : Legal K H q) (e : p.target=q.target) :
    p.home=q.home := by
  obtain ⟨op,d,a⟩ := target_info l m e
  have eq (i : ℕ) (hi : p.d≤i) : p.addr i = q.addr i := by
    rcases Nat.eq_or_lt_of_le hi with h|h
    · subst i
      simpa only [Job.a,← d] using a
    have le : p.toLevel ≤ p.d := by unfold toLevel; split <;> omega
    have ne : q.toLevel ≤ q.d := by unfold toLevel; split <;> omega
    have v := congrFun (congrArg Place.path e) i
    simpa only [target,path,ite_eq_left (show p.toLevel<i by omega),
      ite_eq_left (show q.toLevel<i by omega)] using v
  funext i
  by_cases u : p.d≤i
  · simp only [home,key,slot,rank,← d,op,eq _ u]
  simp only [home,key,slot,rank,← d,op,ite_eq_right u]

end Job

variable {K : Arity} {H n i j : ℕ} {f : ℕ → Job}

theorem Walk.distinct (a : Walk K H n f) (ij : i<j) (jn : j<n) :
    (f i).target ≠ (f j).target := by
  intro e
  have h := a.logical ij jn
  rw [target_home (a.legal _ (by omega)) (a.legal _ jn) e] at h
  exact Before.irrefl h

theorem root_ne {p q : Job} (l : Legal K H p) (high : q.d=H)
    (op : q.op=0) (child : q.a=0) : p.target ≠ q.source := by
  intro e
  have k : p.toKind=q.fromKind := congrArg Place.kind e
  have d : p.toLevel=q.fromLevel := congrArg Place.level e
  have c : p.toCount=q.fromCount := congrArg Place.count e
  have := l.level
  have := l.kind
  have := l.first
  have := l.last
  have := l.high
  simp only [toKind,fromKind,toLevel,fromLevel,toCount,fromCount,op,child] at k d c
  split_ifs at k d c <;> omega

end Barrier.Timeline

