import Triad.Script

/-! Reading a path on frozen stationary data. Different numbers of
turns are allowed initially. Source equality will force their lengths
to agree, even when the outgoing barriers do not. -/
namespace Barrier.Device
noncomputable section
open Timeline Timeline.Job
universe u v w

variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n m q j k i h t : ℕ} {f g : ℕ → Job}
  {x y z : W} {p r : Job}

theorem single_barrier (L : D.Laws K H) (a : Walk K H n f) (w : Walk K H m g)
    (qn : q≤n) (jm : j≤m) (u : (D.layout H f).Cut q x) (v : (D.layout H g).Cut j x)
    (iq : i<q) (ij : i<j) (e : (f i).bare=(g i).bare) : f i=g i := by
  have b := Layout.Cut.barriers u (L.good a (by omega)) iq
  have c := Layout.Cut.barriers v (L.good w (by omega)) ij
  have boxes := congrArg Job.box e
  change (f i).box=(g i).box at boxes
  have start := congrArg Job.g e
  change (f i).g=(g i).g at start
  apply Job.full e
  change barrier (fun k => D.grade x ((f i).box k)) (f i).g H = (f i).b at b
  rw [← b,boxes,start]
  exact c

theorem read_job (L : D.Laws K H) (a : Script K H n f) (w : Script K H m g)
    (qn : q<n) (jm : j<m) (u : (D.layout H f).Cut q x) (v : (D.layout H g).Cut j x)
    (iq : i≤q) (ij : i≤j) : (f i).bare=(g i).bare := by
  induction i with
  | zero => exact a.initial w (by omega) (by omega)
  | succ i ih =>
    have h := single_barrier L a.toWalk w.toWalk qn.le jm.le u v iq ij (ih (by omega) (by omega))
    exact a.successor w (by omega) (by omega) h

theorem position (L : D.Laws K H) (a : Script K H n f) (w : Script K H m g)
    (qn : q<n) (jm : j<m) (u : (D.layout H f).Cut q x) (v : (D.layout H g).Cut j x)
    (s : (f q).source=(g j).source) : q=j := by
  rcases lt_trichotomy q j with e|e|e
  · have h : (f q).bare.source=(g q).bare.source :=
      congrArg Job.source (read_job L a w qn jm u v le_rfl e.le)
    exact (w.places e jm (h.symm.trans s)).elim
  · exact e
  have h : (f j).bare.source=(g j).bare.source :=
    congrArg Job.source (read_job L a w qn jm u v e.le le_rfl)
  exact (a.places e qn (h.trans s.symm)).elim

def Causal (D : Device W C A) := ∀ p, D.info p = D.info p.bare

theorem read_prefix (L : D.Laws K H) (gx : D.guess = guide K H) (cx : D.Causal)
    (a : Script K H n f) (w : Script K H m g) (qn : q<n) (qm : q<m)
    (u : (D.layout H f).Cut q x) (v : (D.layout H g).Cut q x) :
    D.Sync f g q := by
  have e := read_job L a w qn qm u v le_rfl le_rfl
  have d := congrArg Job.d e
  have z := congrArg Job.g e
  have b := congrArg Job.box e
  refine ⟨?_,d,z,b,?_,?_⟩
  · intro i iq
    exact single_barrier L a.toWalk w.toWalk qn.le qm.le u v iq iq
      (read_job L a w qn qm u v iq.le iq.le)
  · rw [cx (f q),cx (g q),e]
  rw [gx]
  have h := congrArg (guide K H) e
  exact h

/-- The source whose rotation is merely hypothetical inherits all the
previously consulted barriers from the actual predecessor. -/
theorem preserved (a : Walk K H n f) (qn : q<n) (u : (D.layout H f).Cut q x)
    (e : D.Rotation (f q) h x y) (d : D.Rotation (f q) t z y) :
    (D.layout H f).Cut q z := by
  intro i iq
  have eq (k : ℕ) (lo : (f i).g≤k) (hi : k≤(f i).b) :
      (D.layout H f).grades i z k = (D.layout H f).grades i x k :=
    (d.away _ (a.fresh iq qn lo hi)).1.trans (e.away _ (a.fresh iq qn lo hi)).1.symm
  obtain ⟨r,s⟩ := u _ iq
  refine ⟨?_,?_⟩
  · change 6 ≤ (D.layout H f).grades i z (f i).b
    rw [eq _ (a.legal _ (by omega)).last le_rfl]
    exact r
  intro k lo hi
  rw [eq _ lo hi.le]
  exact s _ lo hi

end
end Barrier.Device

