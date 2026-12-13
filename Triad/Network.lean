import Triad.BatchCost
import Triad.RouteCount

/-! Realize a directed graph of sweeps by literal trips, including
the short first sweep of each open chain. -/
namespace Barrier.Lift
noncomputable section
open Paths Gap Tracks Assemble
open scoped Classical

structure Network (E X α : Type) (g : ℕ) where
  s : E → X
  t : E → X
  jobs : E → List (Trip α g)
  track : E → ℕ
  mask : E → Mask g
  port : X → Port α

namespace Network
variable {E X α : Type} {g c U : ℕ} {β : ℕ → Type} {o : α} {a : List α}
  {F : Fleet α β} {R : Relays β g} {L K : List E} {N : Network E X α g}

def trips (N : Network E X α g) (L : List E) := L.flatMap N.jobs
def weight (N : Network E X α g) (L : List E) := (L.map (fun e => N.track e+2)).sum
def count (N : Network E X α g) (L : List E) (U : ℕ) : Stats :=
  ⟨U,excess N.s N.t L,N.weight L,(N.trips L).length⟩

structure Good (F : Fleet α β) (R : Relays β g) (a : List α) (o : α)
    (N : Network E X α g) (L : List E) : Prop where
  batch : ∀ e∈L, Batch F R o (N.track e) (N.mask e) (N.jobs e)
  body : ∀ e∈L, ∀ T∈N.jobs e, T.body.Perm a
  active : ∀ e∈L, N.jobs e≠[]
  travel : ∀ e∈L, Travel (N.port (N.s e)) (N.jobs e) (N.port (N.t e))
  once : (N.trips L).Nodup
  starts : (L.map N.s).Nodup
  stops : (L.map N.t).Nodup
  period : Long N.s N.t (a.length^6) L

theorem weight_ge (N : Network E X α g) (L : List E) : L.length≤N.weight L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons,show N.weight (a::L)=N.track a+2+N.weight L by simp [weight]]
    omega

variable (h : Good F R a o N L)
include h

theorem Good.allowed {T : Trip α g} (p : T∈N.trips L) : Eligible F R a o T := by
  obtain ⟨e,f,w⟩ := List.mem_flatMap.mp p
  exact ⟨h.body _ f _ w,_,_,(h.batch _ f).all _ w⟩

theorem Good.connected {u v : X} (q : Follows N.s N.t u K v)
    (p : ∀ e∈K, e∈L) : Travel (N.port u) (N.trips K) (N.port v) := by
  induction q with
  | stay => exact .nil _
  | step e r ih =>
    exact (h.travel _ (p _ List.mem_cons_self)).join (ih fun _ m => p _ (List.mem_cons_of_mem _ m))

theorem Good.occupied (q : K≠[]) (p : ∀ e∈K, e∈L) : N.trips K≠[] := by
  obtain ⟨e,f⟩ := List.exists_mem_of_ne_nil _ q
  obtain ⟨t,w⟩ := List.exists_mem_of_ne_nil _ (h.active _ (p e f))
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨e,f,w⟩ : t∈K.flatMap N.jobs)

theorem Good.cost (p : ∀ e∈K, e∈L) :
    charge (N.trips K)≤2*(N.trips K).length+2*N.weight K ∧
    wraps (N.trips K)≤K.length := by
  induction K with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e K ih =>
    have b := h.batch _ (p _ List.mem_cons_self)
    obtain ⟨r,s⟩ := ih fun _ m => p _ (List.mem_cons_of_mem _ m)
    rw [show N.trips (e::K)=N.jobs e++N.trips K from List.flatMap_cons,
      show N.weight (e::K)=N.track e+2+N.weight K by simp [weight],
      show charge (N.jobs e++N.trips K)=charge (N.jobs e)+charge (N.trips K) by simp [charge],
      show wraps (N.jobs e++N.trips K)=wraps (N.jobs e)+wraps (N.trips K) by simp [wraps],
      List.length_append,List.length_cons]
    have := b.bill
    have := b.wrap
    omega

end Network
end
end Barrier.Lift

