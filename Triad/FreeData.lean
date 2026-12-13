import Triad.TreeHit
import Mathlib.Data.Finset.Prod

/-! Free register data. The admissible files and lights are closed
in both directions under each local update. No condition is imposed
on a free value at a leaf that was not present at the root. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical

abbrev FreeData := ℕ × Latent × ℕ × Lights × File

structure Stock (K : Arity) (c : Config) where
  phases : Finset Latent
  lights : Finset Lights
  files : Finset File
  live : ∀ B∈phases, ∀ p, B p≠0
  lit : ∀ p, Proper K c.H p → ∀ h, p.d≤h → h≤c.H → ∀ L, raised L (whereAt p h)∈lights ↔ L∈lights
  file : ∀ i, i<64 → ∀ j, 1≤j → j≤c.H → ∀ (R : File) (m : Message),
    Function.update R (i,j) m∈files ↔ R∈files

def FreeData.initial (c : Config) (x : FreeData) :=
  Badge.root c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def Tail.Frame.free {α U D : Type} {s t : ℕ} {P : Kit α U D s t} (x : Frame P) : FreeData :=
  (x.time,x.B,x.clock,x.raw.val.light,x.R)

namespace Stock
open Finset
variable {K : Arity} {c : Config} (A : Stock K c)

def free := range 64 ×ˢ (A.phases ×ˢ (range (c.A^c.k) ×ˢ (A.lights ×ˢ A.files)))

theorem card : A.free.card=64*(A.phases.card*(c.A^c.k*(A.lights.card*A.files.card))) := by
  simp [free]

theorem mem {u : FreeData} : u∈A.free ↔
    u.1<64 ∧ u.2.1∈A.phases ∧ u.2.2.1<c.A^c.k ∧ u.2.2.2.1∈A.lights ∧ u.2.2.2.2∈A.files := by
  simp only [free,mem_product,mem_range]

theorem edit (t j : ℕ) (h : 1≤j) (k : j≤c.H) (R : File) (m : Message) :
    Function.update R (t%64,j) m∈A.files ↔ R∈A.files :=
  A.file _ (Nat.mod_lt _ (by decide)) _ h k R m

theorem overwrite (t : ℕ) (r : Record) (R : File)
    (h : ∀ n, r=some n → 1≤n.level ∧ n.level≤c.H) :
    overlay t r R∈A.files ↔ R∈A.files := by
  cases r with
  | none => exact Iff.rfl
  | some p =>
    have e := h p rfl
    exact A.edit _ _ e.1 e.2 _ _

theorem view (t : ℕ) (r : Store)
    (x : ∀ n, r.page.recent=some n → 1≤n.level ∧ n.level≤c.H)
    (y : ∀ n, r.page.due=some n → 1≤n.level ∧ n.level≤c.H) :
    r.view t∈A.files ↔ r.R∈A.files :=
  (A.overwrite _ _ _ x).trans (A.overwrite _ _ _ y)

end Stock
end
end Barrier

