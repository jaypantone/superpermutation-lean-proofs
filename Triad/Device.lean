import Triad.CutWindow
import Triad.Synthesis

/-! A matching device consists of local operations, not trees of
histories. The command type may encode the local data from which the
section for a particular height is chosen. The option-valued probe is
absent on failure, and otherwise gives the former grade. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
open scoped Classical
universe u v w

abbrev Entry := ℕ × ℕ
abbrev File := Entry → Message

structure Device (W : Type u) (C : Type v) (A : Type w) where
  grade : W → Box → ℕ
  mass : W → Box → Digit
  edge : Job → C → ℕ → W → W → Prop
  trial : Job → C → ℕ → W → Option ℕ
  info : Job → W → A
  guess : Job → ℕ → Option Job
  request : ℕ → A → Message → Message → Message → Message → C

namespace Device
variable {W : Type u} {C : Type v} {A : Type w}
variable (D : Device W C A) (K : Arity) (H : ℕ)

def sheet (p : Job) (x : W) : Sheet :=
  ⟨fun h => D.grade x (p.box h), fun h => D.mass x (p.box h)⟩

def probe (p : Job) (x : W) : Probe C :=
  ⟨D.sheet p x, p.g, p.b, fun c h => D.trial p c h x ≠ none,
    fun c h => (D.trial p c h x).getD 0⟩

def layout (f : ℕ → Job) : Layout W C Box where
  H := H
  start q := (f q).g
  bound q := (f q).b
  cell q := (f q).box
  grade := D.grade
  edge q := D.edge (f q)

/-- Observable effects that even an unrequested rotation must have.
No matching, chosen site, barrier or arrival is assumed. -/
structure Rotation (p : Job) (h : ℕ) (x y : W) : Prop where
  away : ∀ z, z ≠ p.box h → D.grade x z = D.grade y z ∧ D.mass x z = D.mass y z
  update : D.grade y (p.box h) ≤ D.grade x (p.box h)+1 ∧
    D.grade x (p.box h) ≤ D.grade y (p.box h)+1 ∧
    D.mass y (p.box h) = D.mass x (p.box h)+1
  lower : ∀ r d t, t < h → D.trial r d t x = D.trial r d t y
  light : ∀ r, r.d ≤ p.d → D.info r x = D.info r y

def Fwd (p : Job) (c : C) (h : ℕ) (x : W) := ∃ y, D.edge p c h x y
def Bwd (p : Job) (c : C) (h : ℕ) (y : W) := ∃ x, D.edge p c h x y

/-- Only single-turn laws. In particular neither a multi-turn inverse
nor even dependence of the *chosen* command on old data is a premise. -/
structure Laws : Prop where
  possible : ∀ p b r, D.guess p b = some r → Possible K p r
  forward : ∀ p c h x y z, D.edge p c h x y → D.edge p c h x z → y=z
  reverse : ∀ p c h x y z, D.edge p c h x z → D.edge p c h y z → x=y
  earlier : ∀ p c h x y, D.edge p c h x y →
    ∀ t, p.g ≤ t → t < h → (D.Fwd p c t x ↔ D.Bwd p c t y)
  ready : ∀ p, Legal K H p → ∀ c h x, p.g ≤ h → h ≤ H →
    1 ≤ D.grade x (p.box h) → D.Fwd p c h x ∧ D.Bwd p c h x
  away : ∀ p c h x y, D.edge p c h x y → ∀ z, z ≠ p.box h →
    D.grade x z = D.grade y z ∧ D.mass x z = D.mass y z
  update : ∀ p c h x y, D.edge p c h x y →
    D.grade y (p.box h) ≤ D.grade x (p.box h)+1 ∧
    D.grade x (p.box h) ≤ D.grade y (p.box h)+1 ∧
    D.mass y (p.box h) = D.mass x (p.box h)+1
  rejects : ∀ p c h y, ¬D.Bwd p c h y → D.trial p c h y = none
  accepts : ∀ p c h x y, D.edge p c h x y → D.trial p c h y = some (D.grade x (p.box h))
  lower : ∀ p c h x y, D.edge p c h x y → ∀ r d t, t < h →
    D.trial r d t x = D.trial r d t y
  light : ∀ p c h x y, D.edge p c h x y → ∀ r, r.d ≤ p.d → D.info r x = D.info r y

variable {D K H} {n i q h : ℕ} {x y : W} {c : C} {p r : Job} {f : ℕ → Job}

theorem Laws.good (L : D.Laws K H) (a : Walk K H n f) (qn : q < n) :
    (D.layout H f).Good q where
  lo := (a.legal q qn).last
  hi := (a.legal q qn).high
  fresh _ iq _ lo hi _ _ _ := a.fresh iq qn lo hi
  next := L.forward (f q)
  prev := L.reverse (f q)
  same := L.earlier (f q)
  ready c h y lo hi g :=
    (L.ready _ (a.legal q qn) c h y lo hi (Nat.le_trans (by decide : 1 ≤ 6) g)).2
  off _ _ _ _ e _ ne := (L.away _ _ _ _ _ e _ ne).1
  edit _ _ _ _ e := (L.update _ _ _ _ _ e).1

theorem Laws.rotation (L : D.Laws K H) (e : D.edge p c h x y) : D.Rotation p h x y :=
  ⟨L.away _ _ _ _ _ e,L.update _ _ _ _ _ e,L.lower _ _ _ _ _ e,L.light _ _ _ _ _ e⟩

theorem Rotation.fixed (e : D.Rotation p h x y)
    (free : ∀ t, r.box t ≠ p.box h) : D.sheet r x = D.sheet r y := by
  unfold sheet
  exact congrArg₂ Sheet.mk (funext fun i => (e.away _ (free i)).1)
    (funext fun i => (e.away _ (free i)).2)

theorem Laws.fixed (L : D.Laws K H) (e : D.edge p c h x y)
    (free : ∀ t, r.box t ≠ p.box h) : D.sheet r x = D.sheet r y :=
  (L.rotation e).fixed free

theorem Rotation.unaffected (e : D.Rotation p h x y)
    (free : ∀ t, r.box t ≠ p.box h)
    (small : ∀ t, r.g ≤ t → t < r.b → t < h) (d : C) :
    (D.probe r x).restore d = (D.probe r y).restore d := by
  refine Probe.congr (e.fixed free) rfl rfl ?_ ?_
  · intro t g b
    simp only [probe,e.lower r d t (small t g b)]
  intro t g b _
  simp only [probe,e.lower r d t (small t g b)]

end Device
end
end Barrier


