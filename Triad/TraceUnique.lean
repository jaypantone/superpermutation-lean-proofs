import Triad.FullTrail

/-! A projected trace that does not repeat a source determines at
most one full trace through any specified interleaving there. -/
namespace Barrier.Lift
noncomputable section
open Paths
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g}
  {k : Fin g} {M : Mask g} {s t : Local (β i) g}
  {U : Trace (Local (β i) g) g} {A B : Trace (Point α g) g}
  {C : Course (Local (β i) g) g} {J H : Course (Point α g) g}

namespace Full
variable {V Y : Point α g}
def sameCut (P : Point α g) (A : Trace (Point α g) g) (Q V : Point α g)
    (B : Trace (Point α g) g) (Y : Point α g) :=
  P=V ∨ Q=Y ∨ ∃ D, D∈A.map Dart.s ∧ D∈B.map Dart.s

theorem unique (n : a.Nodup) (h : Full F R a o i M P A Q) (r : Full F R a o i M V B Y)
    (eq : A.map (Dart.map (Point.scan F i))=B.map (Dart.map (Point.scan F i)))
    (nod : ((A.map Dart.s).map (Point.scan F i)).Nodup) (z : sameCut P A Q V B Y) :
    P=V ∧ A=B ∧ Q=Y := by
  induction A generalizing P V B with
  | nil =>
    have t : B=[] := List.map_eq_nil_iff.mp eq.symm
    subst B
    rw [←h.trail.empty,←r.trail.empty] at z ⊢
    simpa [sameCut] using z
  | cons d A ih =>
    cases B with
    | nil => contradiction
    | cons e B =>
      obtain ⟨hd,f,t⟩ := h.part
      obtain ⟨re,u,v⟩ := r.part
      subst P V
      obtain ⟨a,b⟩ := List.cons.inj eq
      have scan : d.s.scan F i=e.s.scan F i := congrArg Dart.s a
      have k : d.k=e.k := congrArg (Dart.k (S:=Local (β i) g)) a
      obtain ⟨absent,small⟩ := List.nodup_cons.mp nod
      have c : (A.map Dart.s).map (Point.scan F i)=(B.map Dart.s).map (Point.scan F i) := by
        simpa [List.map_map,Function.comp_def,Dart.map] using congrArg (List.map Dart.s) b
      have next : sameCut d.t A Q e.t B Y := by
        by_cases same : d.s=e.s
        · refine Or.inl (f.unique n h.start.toSound ?_)
          rw [same,k]; exact u
        rcases z with q|q|⟨Z,m,l⟩
        · contradiction
        · exact Or.inr (Or.inl q)
        rcases List.mem_cons.mp m with rfl|m <;> rcases List.mem_cons.mp l with q|l
        · contradiction
        · rw [c] at absent
          exact (absent (List.mem_map_of_mem l)).elim
        · subst Z
          exact (absent (List.mem_map.mpr ⟨e.s,m,scan.symm⟩)).elim
        exact Or.inr (Or.inr ⟨Z,m,l⟩)
      obtain ⟨eqt,eqA,eqQ⟩ := ih t v b small next
      have eqs : d.s=e.s := f.inverse n t.start.toSound (by rw [eqt,k];exact u)
      have edge : d=e := by cases d;cases e;congr
      exact ⟨eqs,by rw [edge,eqA],eqQ⟩

end Full
end
end Barrier.Lift

