import Triad.Device

/-! The tree decoder. At step q a single record is overwritten by the
sum with its forecast. With respect to that new file, the request uses
just the indicated three records and one forecast recovered by replay. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
open scoped Classical
universe u v w

namespace Device
variable {W : Type u} {C : Type v} {A : Type w}
variable (D : Device W C A) (H : ℕ)

def answer (x : W) (r : Job) : Tests :=
  tests (D.sheet r x).grade (D.sheet r x).mass r.g H

def lookup (p : Job) (x : W) : Answers := fun b =>
  match D.guess p b with
  | none => 0
  | some r => D.answer H x r

def message (p : Job) (x : W) : Message :=
  prediction (D.sheet p x).grade p.g H (D.lookup H p x)

def branch (p s : Job) (x : W) (b : ℕ) : Alternative :=
  match D.guess p b with
  | none => .inr 0
  | some r => if s.d = r.d then .inl r.g else .inr (D.answer H x r)

variable (f : ℕ → Job) (time : ℕ)
abbrev key (f : ℕ → Job) (time : ℕ) := Window.indexAt f time

def make (q : ℕ) (x : W) (R : File) (old : Message) : C :=
  D.request q (D.info (f q) x) (R (key f time q))
    (if 2 ≤ q then R (key f time (q-2)) else 0)
    old (if 3 ≤ q then R (key f time (q-3)) else 0)

def segment (i : ℕ) (x : W) (R : File) : Segment C where
  H := H
  box k := D.probe (f (i-2+k)) x
  branch k := D.branch H (f (i-2+k)) (f (i-2+k+1)) x
  make k := D.make f time (i+k) x R

def query (q : ℕ) (x : W) (R : File) : Query C :=
  if q < 2 then .direct (D.make f time q x R 0)
  else .replay (D.segment H f time (restart f q) x R) (q-restart f q)

def control : Controller (D.layout H f) Entry where
  key := key f time
  signal q := D.message H (f q)
  pre := D.query H f time
  post := D.query H f time

abbrev program := (D.control H f time).toProgram

variable {D H f} {K : Arity} {n i q h : ℕ} {x y : W} {c : C} {p r : Job}

theorem Laws.still (L : D.Laws K H) (win : Window K H n f i q)
    (e : D.Rotation (f q) h x y) {k : ℕ} (ik : i ≤ k+2) (kq : k+1 < q) :
    D.branch H (f k) (f (k+1)) x = D.branch H (f k) (f (k+1)) y := by
  funext b
  unfold branch
  cases a : D.guess (f k) b with
  | none => rfl
  | some r =>
    have eq := e.fixed (r:=r)
      (fun t => win.unused ik kq le_rfl (L.possible _ _ _ a) t h)
    simp only [answer,eq]

theorem Rotation.local_info (win : Window K H n f i q)
    (e : D.Rotation (f q) h x y) {k : ℕ} (ik : i ≤ k) (kq : k ≤ q) (R : File) :
    D.make f time k x R = D.make f time k y R := by
  have le := (win.part ik kq le_rfl).mono.1
  funext m
  unfold make
  rw [e.light _ le]

theorem Laws.same (L : D.Laws K H) (win : Window K H n f i q) (two : 2 ≤ i)
    (e : D.Rotation (f q) h x y) (gh : (f q).g ≤ h) (R : File) :
    Segment.Same (D.segment H f time i x R) (D.segment H f time i y R) (q-i) where
  top := rfl
  restore k kn cmd := by
    have := win.lo
    exact e.unaffected
      (fun t => win.fresh (k:=i-2+k) (by omega) (by omega) le_rfl t h)
      (fun t g b => Nat.lt_of_lt_of_le (win.low (by omega) (by omega) t g b) gh) cmd
  start _ _ := rfl
  branch k kn := by
    have := win.lo
    exact L.still win e (k:=i-2+k) (by omega) (by omega)
  make k kn := by
    have := win.lo
    exact e.local_info time win (k:=i+k) (by omega) (by omega) R

theorem Laws.unread (L : D.Laws K H) (a : Walk K H n f) (root : Root H f)
    (qn : q < n) (e : D.Rotation (f q) h x y) (gh : (f q).g ≤ h) (R : File) :
    Query.Same (D.query H f time q x R) (D.query H f time q y R) := by
  have win := a.after_reset root qn
  unfold query
  split
  · rw [e.local_info time win win.lo le_rfl R]
    exact Query.Same.direct _
  · next large =>
      exact Query.Same.replay (L.same time win (win.seeds root (by omega)).two e gh R)

theorem Laws.stable (L : D.Laws K H) (a : Walk K H n f) (root : Root H f)
    (qn : q < n) : (D.control H f time).Stable q := by
  intro c k x y R _ _ m
  exact L.unread time a root qn (L.rotation m.chosen) m.lo R

/-- The top boxes for this prefix. This only ranges over actual
candidate lists, never over arbitrary functions standing for addresses. -/
def Required (f : ℕ → Job) (H n : ℕ) (z : Box) : Prop :=
  ∃ q, q<n ∧ (f q).box H=z

/-- Every target after a tree prefix, with its actual barriers on the
frozen grades and the nine-unit top condition, has exactly one eligible
preimage. No replay-independence or history assumption is needed. -/
theorem Laws.reach (L : D.Laws K H) (a : Walk K H n f) (root : Root H f)
    (y : Virtual W Entry) (cut : (D.layout H f).Cut n y.raw)
    (cap : ∀ z : Box, Required f H n z → 9 ≤ D.grade y.raw z) :
    ∃! x, (D.program H f time).Path n x y ∧
      (∀ z : Box, Required f H n z → 8 ≤ D.grade x.raw z) :=
  Controller.reach_cut (D.control H f time) n (Required f H n)
    (fun _ qn => L.good a qn) (fun _ qn => L.stable time a root qn) y cut cap

end Device
end
end Barrier


