import Triad.PathData

/-! A record or receipt visible at a cut is from one of the
preceding three jobs. Its level is at most four above the current
phase and is always in the tree. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical

def inRange (H j : ℕ) (r : Record) :=
  ∀ n, r=some n → 1≤n.level ∧ n.level≤H ∧ n.level≤j+4

def localPage (H j : ℕ) (p : Copies) :=
  inRange H j p.recent ∧ inRange H j p.due ∧ inRange H j p.receipt

namespace localPage
variable {K : Arity} {c : Config} {j : ℕ} {r : Store}

theorem physical (h : localPage c.H j r.page) (A : Stock K c) (t : ℕ) :
    r.view t∈A.files ↔ r.R∈A.files :=
  A.view t r (fun n e => ⟨(h.1 n e).1,(h.1 n e).2.1⟩)
    (fun n e => ⟨(h.2.1 n e).1,(h.2.1 n e).2.1⟩)

theorem slip (h : localPage c.H j r.page) (time : ℕ) (z : Message) :
    localPage c.H j (Ledger.next r time none z).page :=
  ⟨fun _ e => by contradiction,h.1,h.2.1⟩

end localPage

namespace Rig.Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Triad.Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

variable (J : Journey R K c a)

theorem distance (e : i≤j) (l : j<J.n+1) :
    (J.f i).d≤(J.f j).d+(j-i) := by
  induction e with
  | refl => omega
  | @step j p ih =>
    have d := ih (by omega)
    have := (J.tree.tree.1.next _ l).levels
    rw [Nat.succ_eq_add_one]
    have v : j+1-i=(j-i)+1 := Nat.succ_sub p
    rw [v]
    omega

theorem recent (e : i≤J.n+1) (l : 1≤k) (h : k≤3)
    (u : i<J.n+1 → j=(J.f i).fromLevel ∨ j=c.H) (v : i=J.n+1 → j=c.H) :
    inRange c.H j (Device.atLag J.f J.start.time J.v i k) := by
  intro n t
  unfold Device.atLag at t
  split at t
  · next w =>
    obtain rfl := Option.some.inj t
    have b := J.tree.tree.1.legal (i-k) (by omega)
    have a := (b.first.trans b.last).trans b.high
    refine ⟨b.level,a,?_⟩
    change (J.f (i-k)).d≤_
    rcases Nat.eq_or_lt_of_le e with z|z
    · rw [v z];omega
    have q := J.distance (Nat.sub_le i k) z
    rcases u z with eq|eq
    · unfold fromLevel at eq
      split at eq <;> omega
    omega
  contradiction

theorem atHead (l : i<J.n+1) :
    localPage c.H (J.f i).fromLevel (J.account i).page := by
  rw [account,Device.pages]
  exact ⟨J.recent l.le (by decide) (by decide) (fun _ => .inl rfl) (fun _ => by omega),
    J.recent l.le (by decide) (by decide) (fun _ => .inl rfl) (fun _ => by omega),
    J.recent l.le (by decide) (by decide) (fun _ => .inl rfl) (fun _ => by omega)⟩

theorem atExtra (i : ℕ) : localPage c.H c.H (J.page i).page := by
  induction i with
  | zero =>
    change localPage c.H c.H (J.account (J.n+1)).page
    rw [account,Device.pages]
    exact ⟨J.recent (k:=1) le_rfl (by decide) (by decide) (fun _ => .inr rfl) (fun _ => rfl),
      J.recent (k:=2) le_rfl (by decide) (by decide) (fun _ => .inr rfl) (fun _ => rfl),
      J.recent (k:=3) le_rfl (by decide) (by decide) (fun _ => .inr rfl) (fun _ => rfl)⟩
  | succ i ih =>
    unfold page
    rw [retire]
    exact localPage.slip (c:=c) ih _ _

end Rig.Journey
end
end Barrier


