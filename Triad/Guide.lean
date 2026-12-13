import Triad.FromOdds

/-! The projected construction for a single track. None of the
hypotheses here refer to other tracks. -/
namespace Barrier.Lift
noncomputable section
open Gap Circle
open scoped Classical

structure Guide (α : Type) (g : ℕ) where
  rule : Rule α (Fin g)
  goal : Value
  path : Mask g → Course (Local α g) g → Prop
  period : ℕ
  clock : Mask g → Local α g → ℕ

namespace Guide
variable {α : Type} {g k : ℕ}

def check (J : Guide α g) : Test α (Fin g) := ⟨J.rule.lab,J.rule.digit,J.goal.residue⟩
def select (J : Guide α g) (M : Mask g) (u : Local α g) := ∃ C, J.path M C ∧ C.cut u
def accepts (J : Guide α g) (W : Gaps α g) (M : Mask g) :=
  ∃ U x a, Labels.Deletes W a x U ∧ J.select M ⟨U,x⟩
def launch (J : Guide α g) (u : Local α g) :=
  ∃ M C, J.path M C ∧ C.s=u
def blocked (J : Guide α g) (u : Local α g) (W : Mask g) :=
  ∃ M C, J.path M C ∧ M≤W ∧ C.t=u ∧ ¬ ∃ H, J.path M H ∧ H.s=u
def incoming (J : Guide α g) (M : Mask g) (u : Local α g) (a : Fin g) :=
  ∃ C, J.path M C ∧ C.landed u a
def outgoing (J : Guide α g) (M : Mask g) (u : Local α g) (b : Fin g) :=
  ∃ C, J.path M C ∧ C.fired u b
def run (J : Guide α g) (M : Mask g) (u : Local α g) (a b : Fin g) :=
  J.incoming M u a ∧ J.outgoing M u b

structure OK (J : Guide α g) (k : ℕ) : Prop where
  trail : ∀ M C, J.path M C → Trail C.s C.path C.t
  plain : ∀ M C, J.path M C → Plain C.path
  sorted : ∀ M C, J.path M C → C.ordered
  long : ∀ M C, J.path M C → 2≤C.path.length
  simple : ∀ M C, J.path M C → C.simple
  history : ∀ M C H u, J.path M C → J.path M H → C.source u → H.source u → C=H
  inverse : ∀ M C H, J.path M C → J.path M H → C.t=H.t → C=H
  cycle : ∀ M C, J.path M C → k^6≤J.period ∧ 0<J.period ∧
    J.clock M C.s<J.period ∧ J.clock M C.t=(J.clock M C.s+1)%J.period
  good : ∀ M u, J.select M u → J.rule.value u.W u.x=J.goal
  clear : ∀ M u b, J.outgoing M u b → M b=0
  separate : ∀ M u a b, J.run M u a b → a≠b
  same : ∀ M u a b c d, J.run M u a b → J.run M u c d → a=c ∧ b=d
  crossing : ∀ M u v a b c d l, J.run M u a b → J.run M v c d →
    J.rule.live u.W l=true → J.rule.live v.W l=true → Rot u l v →
    Visits a.val b.val ⟨l.val,2⟩ → Visits c.val d.val ⟨l.val,0⟩ → False

theorem outgoing.cut {J : Guide α g} {M : Mask g} {u : Local α g} {b : Fin g}
    (r : J.outgoing M u b) : J.select M u := by
  obtain ⟨C,h,d,w,e,_⟩ := r
  exact ⟨C,h,Or.inr (List.mem_map.mpr ⟨d,w,e⟩)⟩

end Guide

namespace Design
variable {β : ℕ→Type} {g k : ℕ}

def book (f : (i : ℕ) → Guide (β i) g) : Catalogue β g :=
  ⟨fun i => (f i).path,fun i => (f i).period,fun i => (f i).clock⟩

def relays (f : (i : ℕ) → Guide (β i) g) (h : ∀ i, (f i).OK k) : Relays β g where
  check i := (f i).check
  select i M W x := (f i).select M ⟨W,x⟩
  valid i _ W x s := congrArg Value.residue ((h i).good _ ⟨W,x⟩ s)
  run i M W x a b := (f i).run M ⟨W,x⟩ a b
  picked _ _ _ _ _ _ r := Guide.outgoing.cut r.2
  clear i _ _ _ _ _ r := (h i).clear _ _ _ r.2

def combine (f : (i : ℕ) → Guide (β i) g) (h : ∀ i, (f i).OK k) : Design β g k where
  R := relays f h
  B := book f
  regular := ⟨fun i => (h i).trail,fun i => (h i).plain,fun i => (h i).sorted,
    fun i => (h i).long,fun i => (h i).simple,fun i => (h i).history,
    fun i => (h i).inverse,fun _ _ _ => .rfl,
    fun i _ C H u a b s t r w => by
      have v : (f i).run _ u a b := ⟨⟨C,s,r⟩,⟨H,t,w⟩⟩
      exact ⟨(h i).separate _ _ _ _ v,v⟩,fun i => (h i).cycle⟩
  disjoint := by
    apply Separated.disjoint (Q:=fun i => (f i).rule)
    refine ⟨fun i M U x => (h i).same M ⟨U,x⟩,?_,?_⟩
    · intro i M U V x y a b c d r t
      exact ((h i).good _ ⟨U,x⟩ (Guide.outgoing.cut r.2)).trans
        ((h i).good _ ⟨V,y⟩ (Guide.outgoing.cut t.2)).symm
    intro i M U V x y a b c d l z r t e p s q v
    exact (h i).crossing _ ⟨U,x⟩ ⟨V,y⟩ _ _ _ _ _ r t e p ⟨z,s,q,fun _ n => (v _ n).symm⟩

end Design
end
end Barrier.Lift

