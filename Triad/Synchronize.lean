import Triad.Spool

/-! The decoder has no access to its own eventual barrier. In
particular two histories may be compared immediately before a job
whose eventual barriers in the two forward executions need not agree. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
universe u v w

namespace Device
variable {W : Type u} {C : Type v} {A : Type w} (D : Device W C A)
  {H : ℕ} {K : Arity} {n i q h : ℕ} {f g : ℕ → Job} {p r : Job} {x y : W}

structure Sync (f g : ℕ → Job) (q : ℕ) : Prop where
  past : ∀ k, k < q → f k = g k
  level : (f q).d = (g q).d
  start : (f q).g = (g q).g
  sites : (f q).box = (g q).box
  aux : D.info (f q) = D.info (g q)
  answers : D.guess (f q) = D.guess (g q)

variable {D}

theorem restart_agrees (e : ∀ k, k < q → f k = g k) : restart f q = restart g q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [restart,restart,e _ (by omega),ih (fun k l => e k (by omega))]

namespace Sync
variable (s : D.Sync f g q)
include s

theorem same_key (time : ℕ) {k : ℕ} (kq : k ≤ q) :
    key f time k = key g time k := by
  unfold key Window.indexAt
  rcases Nat.eq_or_lt_of_le kq with e|e
  · rw [e,s.level]
  rw [s.past _ e]

theorem same_make (time : ℕ) {k : ℕ} (kq : k ≤ q) (x : W) (R : File) :
    D.make f time k x R = D.make g time k x R := by
  have info : D.info (f k) = D.info (g k) := by
    rcases Nat.eq_or_lt_of_le kq with e|e
    · rw [e]; exact s.aux
    rw [s.past _ e]
  funext m
  unfold make
  rw [info,s.same_key time kq,s.same_key time (k:=k-2) (by omega),
    s.same_key time (k:=k-3) (by omega)]

theorem equal_segment (H time : ℕ) (two : 2 ≤ i) (iq : i ≤ q) (x : W) (R : File) :
    Segment.Same (D.segment H f time i x R) (D.segment H g time i x R) (q-i) where
  top := rfl
  restore k l c := by simp only [segment,s.past (i-2+k) (by omega)]
  start k l := by simp only [segment,s.past (i-2+k) (by omega)]
  branch k l := by simp only [segment,s.past (i-2+k) (by omega),s.past (i-2+k+1) (by omega)]
  make k l := s.same_make time (k:=i+k) (by omega) x R

theorem same_query (time : ℕ) (a : Walk K H n f) (root : Root H f)
    (qn : q < n) (x : W) (R : File) :
    (D.query H f time q x R).read = (D.query H g time q x R).read := by
  have w := a.after_reset root qn
  unfold query
  rw [← restart_agrees s.past]
  split
  · rw [s.same_make time le_rfl]
  · next h =>
      exact (s.equal_segment H time (w.seeds root (by omega)).two w.lo x R).independent

theorem sheet (x : W) : D.sheet (f q) x = D.sheet (g q) x := by
  simp only [Device.sheet,s.sites]

theorem message (H : ℕ) (x : W) : D.message H (f q) x = D.message H (g q) x := by
  unfold Device.message Device.lookup
  rw [s.sheet,s.start,s.answers]

end Sync

theorem Rotation.effect (e : D.Rotation p h x y) :
    Edit (D.sheet p y).grade (D.sheet p x).grade h ∧
    MassEdit (D.sheet p y).mass (D.sheet p x).mass h := by
  have ne (t : ℕ) (th : t ≠ h) : p.box t ≠ p.box h := fun a => th (congrArg Box.height a)
  obtain ⟨a,b,m⟩ := e.update
  exact ⟨⟨fun t th => (e.away _ (ne t th)).1,a,b⟩,
    ⟨fun t th => (e.away _ (ne t th)).2,m⟩⟩

theorem Rotation.answers (e : D.Rotation p h x y) (L : D.Laws K H) :
    D.lookup H p x = D.lookup H p y := by
  funext b
  unfold lookup
  cases a : D.guess p b with
  | none => rfl
  | some r =>
    have eq := e.fixed (r:=r) (fun t => ((L.possible _ _ _ a).disjoint h t).symm)
    simp only [answer,eq]

end Device
end
end Barrier

