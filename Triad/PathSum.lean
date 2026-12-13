import Triad.Lamps

/-! Reading the path sum from a location. A W phase includes its local
child even though that index is stored at the node itself. -/
namespace Barrier.Marker
noncomputable section
open Timeline Timeline.Job Finset
open scoped Classical

def tracked (s : Place) (k : ℕ) : Lamp :=
  ⟨k,fun i => if k ≤ i then placeAt s i else 0⟩

def onPath (s : Place) (H : ℕ) (L : Lights) : Trit :=
  (∑ i ∈ Icc (s.level+1) (H+1), L (tracked s i)) +
    if s.kind=2 then L (tracked s s.level) else 0

def reads (s : Place) (K : Arity) (L : Lights) : Trit :=
  if s.count < K s.level then L (tracked s s.level) else 0

variable {p u : Job} {K : Arity} {H h : ℕ}

theorem tracked_high (p : Job) (k d n i : ℕ) (hi : d < i) :
    tracked ⟨k,d,n,p.path d⟩ i = lamp p i := by
  unfold tracked lamp
  congr 1
  funext j
  by_cases e : i ≤ j
  · simp [e,placeAt,Job.path,show d < j by omega,show j≠d by omega]
  simp [e]

theorem tracked_own (p : Job) (k : ℕ) :
    tracked ⟨k,p.d,p.a,p.path p.d⟩ p.d = lamp p p.d := by
  unfold tracked lamp
  congr 1
  funext j
  rcases lt_trichotomy j p.d with l|l|l
  · simp [show ¬ p.d ≤ j by omega]
  · subst j
    simp [placeAt,Job.a]
  simp [placeAt,Job.path,l,l.ne']

theorem core (p : Job) (k d n H : ℕ) (L : Lights) :
    onPath ⟨k,d,n,p.path d⟩ H L = (∑ i ∈ Icc (d+1) (H+1), L (lamp p i)) +
      if k=2 then L (tracked ⟨k,d,n,p.path d⟩ d) else 0 := by
  unfold onPath
  apply congrArg (fun a => a + _)
  apply sum_congr rfl
  intro i mem
  rw [tracked_high p k d n i (mem_Icc.mp mem).1]

theorem extra (a : Legal K H p) (L : Lights) :
    (∑ i ∈ Icc (p.d-1+1) (H+1), L (lamp p i)) =
      total p H L + L (lamp p p.d) := by
  have := a.first
  have := a.last
  have := a.high
  rw [Nat.sub_add_cancel a.level]
  have mem : p.d ∈ Icc p.d (H+1) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have er : (Icc p.d (H+1)).erase p.d = Icc (p.d+1) (H+1) := by
    ext i
    simp only [mem_erase,mem_Icc]
    omega
  rw [← sum_erase_add _ _ mem,er]
  rfl

theorem path_source (a : Legal K H p) (L : Lights) :
    onPath p.source H L = total p H L + extraIn p.op (L (lamp p p.d)) := by
  unfold source
  rw [core]
  have := a.kind
  rcases show p.op=0 ∨ p.op=1 ∨ p.op=2 ∨ p.op=3 by omega with e|e|e|e <;>
    simp [fromLevel,fromKind,fromCount,e,extraIn,tracked_own,extra a] <;> rfl

theorem path_target (a : Legal K H p) (L : Lights) :
    onPath p.target H L = total p H L + extraOut p.op (L (lamp p p.d)) := by
  unfold target
  rw [core]
  have := a.kind
  rcases show p.op=0 ∨ p.op=1 ∨ p.op=2 ∨ p.op=3 by omega with e|e|e|e <;>
    simp [toLevel,toKind,toCount,e,extraOut,tracked_own,extra a] <;> rfl

theorem sign_lamp (a : Legal K H p) (L : Lights) (op : p.op=1 ∨ p.op=3) :
    reads p.source K L = L (lamp p p.d) := by
  have ne : p.op≠2 := by omega
  simp [reads,source,fromLevel,fromCount,ne,a.child,tracked_own]

end
end Barrier.Marker

