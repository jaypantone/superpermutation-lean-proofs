import Triad.Return

/-! A fixed scan enters all children of each good node that it visits.
In particular all good leaves occur, with their two home jobs. -/
namespace Barrier.Timeline
open Job
variable {K : Arity} {H n i j k : ℕ} {f : Log} {score : Box → ℕ} {leaf : ℕ → ℕ}

theorem next_time (last : Final K H (f n)) (a : Script K H (n+1) f)
    (l : i≤n) (ne : ¬Final K H (f i)) : i < n ∧ Next K (f i) (f (i+1)) := by
  have h : i<n := by
    by_contra bad
    rw [show i=n by omega] at ne
    contradiction
  exact ⟨h,a.next _ (by omega)⟩

theorem Entered.another (v : Entered f n leaf j k i) (a : Script K H (n+1) f)
    (last : Final K H (f n)) (scan : Frozen score (n+1) f)
    (good : GoodNode K H score leaf j) (more : k+1<K j) :
    ∃ u, Entered f n leaf j (k+1) u := by
  obtain ⟨r,_,time,h,op,num,path⟩ := v.returns a last
  have home := scan.home a good (by omega : r<n+1) h path
  have gap : (f r).a+1<K (f r).d := by rwa [num,h]
  obtain ⟨lt,e⟩ := next_time last a time (fun g => gap.ne g.last)
  have rule := e.rule
  unfold Rule at rule
  refine ⟨r+1,lt,by omega,by omega,by omega,?_⟩
  intro s l
  exact (e.above _ (Or.inl (by omega))).symm.trans (path _ l)

theorem Entered.all (v : Entered f n leaf j 0 i) (a : Script K H (n+1) f)
    (last : Final K H (f n)) (scan : Frozen score (n+1) f)
    (good : GoodNode K H score leaf j) (lt : k<K j) :
    ∃ u, Entered f n leaf j k u := by
  induction k with
  | zero => exact ⟨_,v⟩
  | succ k ih =>
    obtain ⟨u,e⟩ := ih (by omega)
    exact e.another a last scan good lt

structure Called (f : Log) (n : ℕ) (leaf : ℕ → ℕ) (j i : ℕ) : Prop where
  time : i≤n
  level : (f i).d=j
  call : (f i).op=1
  address : ∀ r, j≤r → (f i).addr r=leaf r
  home : (f i).g=j ∧ (f i).b=j

theorem Entered.call (v : Entered f n leaf j (leaf j) i) (a : Script K H (n+1) f)
    (last : Final K H (f n)) (scan : Frozen score (n+1) f)
    (good : GoodNode K H score leaf j) :
    Called f n leaf j (i+1) := by
  have op := v.down
  obtain ⟨lt,e⟩ := next_time last a v.time (fun g => by have := g.step; omega)
  have home := scan.home a good (by omega : i<n+1) v.level v.path
  have rule := e.rule
  unfold Rule at rule
  have := v.level
  have d : (f (i+1)).d=j := by omega
  have m : Matches (f (i+1)) leaf j :=
    fun s l => (e.above _ (Or.inl (by omega))).symm.trans (v.path _ l)
  refine ⟨lt,d,by omega,?_,by omega,(scan.home a good (by omega) d m).trans d⟩
  intro s h
  rcases Nat.eq_or_lt_of_le h with e|l
  · subst s
    have eq : (f (i+1)).a=(f i).a := by omega
    have p := eq.trans v.number
    simpa only [Job.a,d] using p
  exact m _ l

theorem Called.descend (v : Called f n leaf j i) (a : Script K H (n+1) f)
    (last : Final K H (f n)) (greater : 1 < j) : Entered f n leaf (j-1) 0 (i+1) := by
  have op := v.call
  obtain ⟨lt,e⟩ := next_time last a v.time (fun g => by have := g.step; omega)
  have := v.level
  have := v.home.2
  have r := e.rule
  unfold Rule at r
  have d : (f (i+1)).d=j-1 := by omega
  refine ⟨lt,d,by omega,by omega,?_⟩
  intro s l
  exact (e.above _ (Or.inr (by omega))).symm.trans (v.address _ (by omega))

theorem GoodLeaf.every (g : GoodLeaf K H score leaf) (a : Script K H (n+1) f)
    (last : Final K H (f n)) (scan : Frozen score (n+1) f) (low : 1≤j) (hi : j≤H) :
    ∃ i, Called f n leaf j i := by
  suffices ∃ i, Entered f n leaf j 0 i by
    obtain ⟨i,v⟩ := this
    have h := g.2 _ low hi
    obtain ⟨r,u⟩ := v.all a last scan h (g.1.bounded _ low hi)
    exact ⟨_,u.call a last scan h⟩
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨0,Nat.zero_le _,a.root.1,a.root.2,a.child,?_⟩
    intro i l
    rw [a.normal 0 (by omega) i (Or.inr l),g.1.outside _ (Or.inr l)]
  | of_succ j h ih =>
    obtain ⟨i,z⟩ := ih (by omega)
    have u := g.2 (j+1) (by omega) h
    obtain ⟨_,e⟩ := z.all a last scan u (g.1.bounded _ (by omega) h)
    exact ⟨_,(e.call a last scan u).descend a last (by omega)⟩

theorem GoodLeaf.visited (g : GoodLeaf K H score leaf) (a : Script K H (n+1) f)
    (last : Final K H (f n)) (scan : Frozen score (n+1) f) :
    ∃ i, Called f n leaf 1 i := by
  have h := a.legal 0 (by omega)
  exact g.every a last scan le_rfl (a.root.1 ▸ h.level)

theorem Called.distinct {leaf' : ℕ → ℕ} (a : Leaf K H leaf) (b : Leaf K H leaf')
    (u : Called f n leaf 1 i) (v : Called f n leaf' 1 i) : leaf=leaf' := by
  funext k
  cases k with
  | zero => rw [a.outside _ (Or.inl rfl),b.outside _ (Or.inl rfl)]
  | succ k => exact (u.address _ (by omega)).symm.trans (v.address _ (by omega))

end Barrier.Timeline

