import Triad.TraceUnique
import Triad.WinCount

/-! A projected catalogue is specified separately at each track
and mask. The conditions involve no outside letters or interleavings. -/
namespace Barrier.Lift
noncomputable section
open Paths
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g}
  {k : Fin g} {M : Mask g} {s t : Local (β i) g}
  {U : Trace (Local (β i) g) g} {A B : Trace (Point α g) g}
  {C : Course (Local (β i) g) g} {J H : Course (Point α g) g}

structure Catalogue (β : ℕ→Type) (g : ℕ) where
  allowed : (i : ℕ) → Mask g → Course (Local (β i) g) g → Prop
  period : ℕ → ℕ
  clock : (i : ℕ) → Mask g → Local (β i) g → ℕ

namespace Catalogue
variable {B : Catalogue β g} {m : ℕ}

structure Regular (B : Catalogue β g) (R : Relays β g) (m : ℕ) : Prop where
  trail : ∀ i M C, B.allowed i M C → Trail C.s C.path C.t
  plain : ∀ i M C, B.allowed i M C → Plain C.path
  sorted : ∀ i M C, B.allowed i M C → C.ordered
  long : ∀ i M C, B.allowed i M C → 2≤C.path.length
  simple : ∀ i M C, B.allowed i M C → C.simple
  history : ∀ i M C H u, B.allowed i M C → B.allowed i M H → C.source u → H.source u → C=H
  inverse : ∀ i M C H, B.allowed i M C → B.allowed i M H → C.t=H.t → C=H
  active : ∀ i M u, R.select i M u.W u.x ↔ ∃ C, B.allowed i M C ∧ C.cut u
  incident : ∀ i M C H u k l, B.allowed i M C → B.allowed i M H → C.landed u k → H.fired u l →
    k≠l ∧ R.run i M u.W u.x k l
  cycle : ∀ i M C, B.allowed i M C → m^6≤B.period i ∧ 0<B.period i ∧
    B.clock i M C.s<B.period i ∧ B.clock i M C.t=(B.clock i M C.s+1)%B.period i

structure Kept (F : Fleet α β) (R : Relays β g) (a : List α) (o : α) (B : Catalogue β g)
    (i : ℕ) (M : Mask g) (J : Course (Point α g) g) : Prop where
  full : Full F R a o i M J.s J.path J.t
  matchPath : B.allowed i M (J.map (Point.scan F i))

theorem Regular.restore (b : B.Regular R m) (n : a.Nodup) (h : P.Live F R a o i M)
    (r : B.allowed i M C) (z : C.cut (P.scan F i)) :
    ∃ J, Kept F R a o B i M J ∧ J.map (Point.scan F i)=C ∧ J.cut P := by
  obtain ⟨X,L,Y,f,s,p,t,q⟩ := Full.through n (b.trail _ _ _ r) (b.plain _ _ _ r) h z
  have e : Course.map (Point.scan F i) ⟨X,L,Y⟩=C := by simp [Course.map,s,p,t]
  exact ⟨_,⟨f,by rw [e];exact r⟩,e,q⟩

theorem Regular.beginning (b : B.Regular R m) (h : P.Live F R a o i M)
    (r : B.allowed i M C) (z : P.scan F i=C.s) :
    ∃ J, Kept F R a o B i M J ∧ J.map (Point.scan F i)=C ∧ J.s=P := by
  obtain ⟨L,Y,f,p,t⟩ := Full.extend (b.trail _ _ _ r) (b.plain _ _ _ r) h z
  have e : Course.map (Point.scan F i) ⟨P,L,Y⟩=C := by simp [Course.map,z,p,t]
  exact ⟨_,⟨f,by rw [e];exact r⟩,e,rfl⟩

theorem Regular.find (b : B.Regular R m) (n : a.Nodup) (h : P.Admitted F R a o i M) :
    ∃ J, Kept F R a o B i M J ∧ J.cut P := by
  obtain ⟨C,r,z⟩ := (b.active _ _ (P.scan F i)).mp h.pick
  obtain ⟨J,q,_,t⟩ := b.restore n h.live r z
  exact ⟨_,q,t⟩

end Catalogue
end
end Barrier.Lift

