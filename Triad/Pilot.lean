import Triad.ActiveTurn

/-! Build guides by restricting a deterministic collection of
sweeps to one check value. For lower bounds on selection one can
work at an arbitrary cut before restricting. -/
namespace Barrier.Lift
noncomputable section
open Gap Circle
open scoped Classical
variable {α : Type} {g k : ℕ} {Q : Rule α (Fin g)} {u v : Local α g} {a b j : Fin g}
  {C H : Course (Local α g) g} {L : Trace (Local α g) g} {M : Mask g}

structure Pilot (α : Type) (g : ℕ) where
  path : Mask g → Course (Local α g) g → Prop
  period : ℕ
  clock : Mask g → Local α g → ℕ

namespace Pilot
variable (p : Pilot α g)

def firing (M : Mask g) (u : Local α g) (b : Fin g) :=
  ∃ C, p.path M C ∧ C.fired u b
def into (M : Mask g) (u : Local α g) (a : Fin g) :=
  ∃ C, p.path M C ∧ C.landed u a
def across (M : Mask g) (u : Local α g) (a b : Fin g) :=
  p.into M u a ∧ p.firing M u b
def has (M : Mask g) (u : Local α g) := ∃ C, p.path M C ∧ C.cut u
def initial (M : Mask g) (u : Local α g) := ∃ C, p.path M C ∧ C.s=u

structure Valid (Q : Rule α (Fin g)) (k : ℕ) : Prop where
  active : ∀ M C, p.path M C → Active Q M C
  sorted : ∀ M C, p.path M C → C.ordered
  long : ∀ M C, p.path M C → 2≤C.path.length
  simple : ∀ M C, p.path M C → C.simple
  history : ∀ M C H u, p.path M C → p.path M H → C.source u → H.source u → C=H
  inverse : ∀ M C H, p.path M C → p.path M H → C.t=H.t → C=H
  cycle : ∀ M C, p.path M C → k^6≤p.period ∧ 0<p.period ∧
    p.clock M C.s<p.period ∧ p.clock M C.t=(p.clock M C.s+1)%p.period
  separate : ∀ M u a b, p.across M u a b → a≠b
  same : ∀ M u a b c d, p.across M u a b → p.across M u c d → a=c ∧ b=d
  crossing : ∀ M u v a b c d l, p.across M u a b → p.across M v c d → Act Q u l v →
    Visits a.val b.val ⟨l.val,2⟩ → Visits c.val d.val ⟨l.val,0⟩ → False

def restrict (Q : Rule α (Fin g)) (z : Value) : Guide α g :=
  ⟨Q,z,fun M C => p.path M C ∧ C.s.check Q=z,p.period,p.clock⟩

variable {p} {z : Value}
theorem across_of (h : (p.restrict Q z).run M u a b) : p.across M u a b := by
  obtain ⟨⟨_,⟨t,_⟩,r⟩,⟨_,⟨v,_⟩,e⟩⟩ := h
  exact ⟨⟨_,t,r⟩,_,v,e⟩

theorem Valid.ok (h : p.Valid Q k) (z : Value) : (p.restrict Q z).OK k where
  trail _ _ r := (h.active _ _ r.1).follows
  plain _ _ r _ m := ((h.active _ _ r.1).steps _ m).1.rot
  sorted _ _ r := h.sorted _ _ r.1
  long _ _ r := h.long _ _ r.1
  simple _ _ r := h.simple _ _ r.1
  history _ _ _ _ r s := h.history _ _ _ _ r.1 s.1
  inverse _ _ _ r s := h.inverse _ _ _ r.1 s.1
  cycle _ _ r := h.cycle _ _ r.1
  good _ _ r := by
    obtain ⟨C,⟨r,d⟩,q⟩ := r
    exact ((h.active _ _ r).constant q).2.symm.trans d
  clear _ _ _ r := by
    obtain ⟨C,⟨r,_⟩,d,t,_,rfl⟩ := r
    exact ((h.active _ _ r).steps _ t).2
  separate _ _ _ _ r := h.separate _ _ _ _ (across_of r)
  same _ _ _ _ _ _ r t := h.same _ _ _ _ _ _ (across_of r) (across_of t)
  crossing _ _ _ _ _ _ _ _ r t a b e :=
    h.crossing _ _ _ _ _ _ _ _ (across_of r) (across_of t) ⟨e,a,b⟩

theorem Valid.select (h : p.Valid Q k) (r : p.has M u) :
    (p.restrict Q (u.check Q)).select M u := by
  obtain ⟨C,a,b⟩ := r
  exact ⟨C,⟨a,((h.active _ _ a).constant b).2⟩,b⟩

theorem Valid.resume (h : p.Valid Q k) (r : (p.restrict Q z).blocked u W) :
    ∃ M C, p.path M C ∧ M≤W ∧ C.t=u ∧ ¬p.initial M u := by
  obtain ⟨M,C,⟨c,e⟩,m,rfl,no⟩ := r
  refine ⟨_,_,c,m,rfl,?_⟩
  rintro ⟨H,f,d⟩
  exact no ⟨H,⟨f,d ▸ (((h.active _ _ c).constant (v:=C.t) (.inl rfl)).2.symm.trans e)⟩,d⟩

end Pilot
end
end Barrier.Lift

