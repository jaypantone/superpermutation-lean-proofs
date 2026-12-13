import Triad.BoundedScript
import Triad.Last

/-! Totality of the schedule table up to the genuine terminal step.
Every job produced here has a provisional barrier equal to its start.
Its actual barrier will be installed from the post-state. -/
namespace Barrier.Timeline
open Job

def following (p : Job) (d op a r g : ℕ) : Job :=
  ⟨d,op,r,g,g,fun i => if i < d then 0 else if i=d then a else p.addr i⟩

structure Follows (K : Arity) (H : ℕ) (p r : Job) : Prop where
  legal : Legal K H r
  next : Next K p r
  normal : r.normal H
  memory : r.op≠2 → r.r=if r.op=3 then p.r else 0

variable {K : Arity} {p : Job} {H d op a r g : ℕ}

theorem following.child : (following p d op a r g).a=a := by simp [following,Job.a]

theorem follows (h : p.normal H) (low : 1≤d) (dg : d≤g) (high : g≤H)
    (kind : op≤3) (child : a<K d)
    (address : p.d<d → a=p.addr d)
    (mem : op≠2 → r=if op=3 then p.r else 0)
    (table : Rule K p (following p d op a r g)) :
    Follows K H p (following p d op a r g) := by
  refine ⟨⟨low,dg,le_rfl,high,kind,by rwa [following.child]⟩,⟨table,?_⟩,?_,mem⟩
  · intro i bound
    change p.d < i ∨ d < i at bound
    have lev : d≤p.d+1 := by
      unfold Rule at table
      simp only [following] at table
      omega
    by_cases eq : i=d
    · subst i
      exact (address (by omega)).symm.trans following.child.symm
    simp only [following,ite_eq_right (by omega : ¬ i < d),ite_eq_right eq]
  intro i no
  change i < d ∨ H< i at no
  simp only [following]
  split
  · rfl
  rw [ite_eq_right (by omega : ¬ i=d)]
  exact h i (by omega)

theorem next_exists (tree : Tree K H) (b : Proper K H p) (notLast : ¬ Final K H p) :
    ∃ r, Follows K H p r := by
  have low := b.legal.level
  have dg := b.legal.first
  have gb := b.legal.last
  have hi := b.legal.high
  have a := b.legal.child
  have op := b.legal.kind
  by_cases d : p.op=0
  · refine ⟨_,follows (op:=1) (r:=0) b.normal low (by omega : p.d≤p.b)
      hi (by decide) a (by omega) (by simp) ?_⟩
    exact Or.inl ⟨d,rfl,rfl,following.child,rfl⟩
  by_cases call : p.op=1
  · by_cases go : p.b=p.d ∧ 1<p.d
    · have e : 1≤p.d-1 := by omega
      refine ⟨_,follows (op:=0) (r:=0) b.normal e le_rfl (by omega) (by decide)
        (tree.live _ e (by omega)) (by omega) (by simp) ?_⟩
      exact Or.inr (Or.inl ⟨call,go.1,go.2,rfl,by change p.d-1+1=p.d; omega,following.child,rfl⟩)
    refine ⟨_,follows (op:=2) (r:=0) b.normal low (by omega : p.d≤p.b)
      hi (by decide) a (by omega) (by simp) ?_⟩
    exact Or.inr (Or.inr (Or.inl ⟨call,by omega,rfl,rfl,following.child,rfl,rfl⟩))
  by_cases up : p.op=2
  · refine ⟨_,follows (op:=3) (r:=p.r) b.normal low (by omega : p.d≤p.b)
      hi (by decide) a (by omega) (by simp) ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨up,rfl,rfl,following.child,rfl⟩)))
  have s : p.op=3 := by omega
  by_cases more : p.b=p.d ∧ p.a+1<K p.d
  · refine ⟨_,follows (op:=0) (r:=0) b.normal low le_rfl (by omega) (by decide)
      more.2 (by omega) (by simp) ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨s,more.1,more.2,rfl,rfl,following.child,rfl⟩))))
  have small : p.d<H := by
    by_contra e
    exact notLast ⟨by omega,s,by omega⟩
  have v := b.allowed (p.d+1) (by omega) small
  refine ⟨_,follows (op:=2) (r:=p.a+1) (g:=max p.b (p.d+1)) b.normal
    (by omega : 1≤p.d+1) (by omega) (by omega) (by decide) v (fun _ => rfl) (by simp) ?_⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s,by omega,rfl,rfl,rfl,rfl⟩))))

end Barrier.Timeline

