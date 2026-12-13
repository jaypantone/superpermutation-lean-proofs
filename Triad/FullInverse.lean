import Triad.SafeRange

/-! Backwards realization of every admissible virtual frame at every
final cut. An unused extra box is unchanged through the tree, so
there is only one unit of loss, even for the union of both sets of
top boxes. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
variable {α U : Type*} {s t : ℕ} {R : Rig α U s t}
  {K : Arity} {c : Config} {i n time : ℕ} {a : Setup R.static c}
  {x y : R.StateAt} {f : Log} {B : Latent} {v : ℕ → Virtual R.State Entry}

theorem extra_untouched {top : Box → Prop} (h : R.history K c.H top time B n f v)
    (i : ℕ) : R.static.grade (v 0).raw (c.box i)=R.static.grade (v n).raw (c.box i) := by
  suffices ∀ j, j≤n → R.static.grade (v 0).raw (c.box i)=R.static.grade (v j).raw (c.box i)
    from this n le_rfl
  intro j l
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨k,_,_,e⟩ := change_box ((ordered_of h.2.2) _ l).turn
    exact (ih (by omega)).trans ((R.static.acts K c.H e).away _
      (c.extra (h.1.legal _ l) k i).symm).1

theorem restore_whole (tree : Tree K c.H) (h : R.cap (AllTop K c.H) y.raw 9)
    (other : ∀ i, i<length c.k → 8≤R.static.grade y.raw (c.box i)) (ct : y.time<64) :
    ∃ x n f v, R.Whole K c x n f v ∧ R.midway x (n+1) (v (n+1))=y := by
  have ready : ReadyAt K c.H 6 (R.static.grade y.raw) :=
    fun z u => Nat.le_trans (by decide : 6≤9) (h z u)
  obtain ⟨n,f,a,last,scan⟩ := scan_exists tree ready
  let T := subtractTime y.time (n+1)
  obtain ⟨b,⟨v,old,e,w⟩,_⟩ := restore_tree a (show contains K c.H (AllTop K c.H) from fun _ u => u)
    (R.virtual y) scan h T y.B
  let x : R.StateAt := ⟨b.raw,y.B,b.R,y.clock,T⟩
  refine ⟨x,n,f,v,⟨short _ _,e,⟨a,?_,old.2.2⟩,last⟩,?_⟩
  · rintro z (z'|⟨i,l,rfl⟩)
    · exact old.2.1 _ z'
    rw [extra_untouched old i,w]
    exact other _ l
  rw [w]
  unfold midway
  simp only [x,T,time_return ct,virtual]

theorem full_inverse (a : Setup R.static c) (tree : Tree K c.H)
    (h : R.cap (topBoxes K c) y.raw 9) (ct : y.time<64) (len : i≤length c.k) :
    ∃! x, R.Reach K c a i x y := by
  let z := {y with time := subtractTime y.time i}
  have endpt : R.display z i=y := by simp only [display,z,time_return ct]
  obtain ⟨u,p,_⟩ := a.recover z len (fun j l =>
    Nat.le_trans (by decide : 1≤9) (h _ (Or.inr ⟨j,Nat.lt_of_lt_of_le l len,rfl⟩)))
  have top : R.cap (AllTop K c.H) u.raw 9 := by
    rintro b ⟨r,pr,rfl⟩
    rw [p.unchanged (fun k _ => c.extra pr.legal _ k)]
    exact h _ (Or.inl ⟨r,pr,rfl⟩)
  have extras (k : ℕ) (l : k<length c.k) : 8≤R.static.grade u.raw (c.box k) := by
    have cur : 9≤R.static.grade z.raw (c.box k) := h _ (Or.inr ⟨k,l,rfl⟩)
    have := (p.margin (c.box k)).1
    omega
  have t : u.time<64 := by rw [← p.data.2.2.1]; exact short _ _
  obtain ⟨x,n,f,v,whole,eq⟩ := restore_whole tree top extras t
  have q : R.Reach K c a i x y := ⟨n,f,v,z,whole,by rwa [eq],endpt.symm⟩
  exact ⟨_,q,fun _ r => r.reverse q⟩

theorem sweep_cover (a : Setup R.static c) (tree : Tree K c.H)
    (h : R.cap (topBoxes K c) y.raw 9) (ct : y.time<64)
    (ck : y.clock<c.A^c.k) :
    ∃! x, R.Sweep K c a x y ∧ x.clock<c.A^c.k ∧ x.B=y.B := by
  obtain ⟨x,p,q⟩ := full_inverse a tree h ct le_rfl
  exact ⟨_,⟨p,(p.clock_bound le_rfl).mp ck,p.retains.symm⟩,fun _ r => q _ r.1⟩

end
end Barrier.Rig

