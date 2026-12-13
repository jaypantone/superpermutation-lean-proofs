import Triad.GoodPath
import Triad.RigRows

/-! The existence of the leaf prefixes on fixed data and their
two-sided realization for every choice of virtual registers. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Ledger Marker

variable {α U : Type*} {s t : ℕ} (R : Rig α U s t)
  (K : Arity) (H : ℕ) (top : Box → Prop)

def cap (x : R.State) (r : ℕ) := ∀ z, top z → r≤R.static.grade x z

def history (time : ℕ) (B : Latent) (n : ℕ) (f : Log)
    (v : ℕ → Virtual R.State Entry) :=
  Script K H n f ∧ R.cap top (v 0).raw 8 ∧
    (R.active K f time B H).Online H f time v n

def contains := ∀ z, AllTop K H z → top z

variable {R K H top} {n i time : ℕ} {B : Latent} {f : Log}
  {v : ℕ → Virtual R.State Entry} {leaf : ℕ → ℕ}

theorem history.trace (a : R.history K H top time B n f v)
    (covers : contains K H top) :
    (R.active K f time B H).Trace H f time v K n ((R.active K f time B H).actual H f time v) := by
  refine a.2.2.trace ((R.rig K f time B).laws _ _) a.1.toWalk a.1.root ?_
  rintro z ⟨q,l,rfl⟩
  exact a.2.1 _ (covers _ ⟨_,a.1.proper l,rfl⟩)

theorem restore_tree (a : Script K H n f) (covers : contains K H top)
    (y : Virtual R.State Entry) (scan : Frozen (R.static.grade y.raw) n f)
    (h : R.cap top y.raw 9) (time : ℕ) (B : Latent) :
    ∃! x, ∃ v, R.history K H top time B n f v ∧ v 0=x ∧ v n=y := by
  have c : ((R.active K f time B H).layout H f).Cut n y.raw := scan
  have useAll := fun i l => covers _ (show AllTop K H ((f i).box H) from ⟨_,a.proper l,rfl⟩)
  obtain ⟨x,⟨⟨cap,v,e,w,u⟩,ok⟩,uniq⟩ :=
    ((R.rig K f time B).laws K H).cover_all a time top useAll y c h
  refine ⟨x,⟨v,⟨a,by rwa [e],u⟩,e,w⟩,?_⟩
  rintro z ⟨s,p,r,l⟩
  have bound := p.2.1
  rw [r] at bound
  refine uniq z ⟨⟨?_,s,r,l,p.2.2⟩,bound⟩
  rintro b ⟨j,g,rfl⟩
  exact bound _ (useAll j g)

theorem cover_good (tree : Tree K H) (covers : contains K H top)
    (y : R.State) (h : R.cap top y 9) :
    ∃ n f, Script K H (n+1) f ∧ Final K H (f n) ∧ Frozen (R.static.grade y) (n+1) f ∧
    ∀ leaf, GoodLeaf K H (R.static.grade y) leaf →
      ∃ i, Called f n leaf 1 i ∧
        ∀ time B F, ∃! x, ∃ v,
          R.history K H top time B (i+1) f v ∧ v 0=x ∧ v (i+1)=⟨y,F⟩ := by
  have ready : ReadyAt K H 6 (R.static.grade y) :=
    fun z u => Nat.le_trans (by decide : 6≤9) (h z (covers _ u))
  obtain ⟨n,f,a,lt,scan⟩ := scan_exists tree ready
  refine ⟨n,f,a,lt,scan,?_⟩
  intro leaf g
  obtain ⟨i,hit⟩ := g.visited a lt scan
  have l : i+1≤n+1 := Nat.succ_le_succ hit.time
  exact ⟨i,hit,fun time B F => restore_tree (a.trim l) covers ⟨y,F⟩ (scan.take l) h time B⟩

end
end Barrier.Rig

