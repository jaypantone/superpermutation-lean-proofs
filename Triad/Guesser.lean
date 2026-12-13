import Triad.Synchronize

/-! It is enough to name any legal representative of the predicted
successor. Its barrier and the unused part of its address are immaterial.
This constructs the lookup used in the detector from the schedule table. -/
namespace Barrier.Timeline
noncomputable section
open Job
open scoped Classical

variable {K : Arity} {H : ℕ} {p s r : Job}

theorem Job.Next.specific (a : Next K p s) (b : Next K p r) :
    s.d=r.d ∧ s.g=r.g ∧ s.box=r.box := by
  have u := a.rule
  have v := b.rule
  unfold Rule at u v
  have eq : s.d=r.d := by omega
  have alt : Possible K p r := ⟨p.b,b⟩
  exact ⟨eq,by omega,alt.boxes a eq⟩

def chooseNext (K : Arity) (H : ℕ) (p : Job) : Option Job :=
  if a : ∃ r, Next K p r ∧ Legal K H r then some (Classical.choose a) else none

def guide (K : Arity) (H : ℕ) (p : Job) (b : ℕ) :=
  chooseNext K H {p with b:=b}

theorem guide_possible {b : ℕ} (a : guide K H p b = some r) : Possible K p r := by
  unfold guide chooseNext at a
  split at a
  · next e =>
      rw [← Option.some.inj a]
      exact ⟨b,(Classical.choose_spec e).1⟩
  contradiction

theorem guide_real (a : Next K p s) (l : Legal K H s) :
    ∃ r, guide K H p p.b = some r ∧ s.g=r.g ∧ s.box=r.box := by
  have e : ∃ r, Next K p r ∧ Legal K H r := ⟨s,a,l⟩
  change ∃ r, chooseNext K H p = some r ∧ _
  unfold chooseNext
  rw [dite_eq_left e]
  exact ⟨_,rfl,(a.specific (Classical.choose_spec e).1).2⟩

end
end Barrier.Timeline

namespace Barrier.Device
noncomputable section
open Timeline Timeline.Job
universe u v w
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n q k : ℕ} {f : ℕ → Job}
  {time : ℕ} {v : ℕ → Virtual W Entry} {u : ℕ → C}

theorem Trace.true_answer (T : D.Trace H f time v K n u)
    (guided : D.guess = guide K H) (l : q+1 < n) :
    D.lookup H (f q) (v q).raw (f q).b =
    tests (D.rawSheet f v (q+1)).grade (D.rawSheet f v (q+1)).mass (f (q+1)).g H := by
  have a := T.walk.next q l
  obtain ⟨r,eq,start,boxes⟩ := guide_real a (T.walk.legal (q+1) l)
  have e : D.rawSheet f v (q+1) = D.sheet r (v q).raw := by
    rw [← T.successor (j:=q) (by omega) (guide_possible eq)]
    simp only [rawSheet,sheet,boxes]
  simp only [lookup,guided,eq,answer,start,e]

theorem Trace.incoming (T : D.Trace H f time v K n u) (qn : q < n)
    (a : (D.layout H f).At q (u q) k (v q).raw (v (q+1)).raw) :
    Arrival (D.sheet (f q) (v (q+1)).raw).grade (D.rawSheet f v q).grade (f q).g k H ∧
    MassEdit (D.sheet (f q) (v (q+1)).raw).mass (D.rawSheet f v q).mass k ∧
    barrier (D.sheet (f q) (v (q+1)).raw).grade (f q).g H = (f q).b := by
  obtain ⟨edit,charge⟩ := T.law.effect a.chosen
  have flag := Layout.Cut.barriers (T.step q qn).2.1 (T.law.good T.walk qn) (by omega)
  refine ⟨⟨edit,a.lo,a.hi,?_,T.after_top qn⟩,charge,flag⟩
  intro j lo hi
  by_contra e
  exact a.skip _ lo hi (T.law.ready _ (T.walk.legal q qn) _ _ _ lo
    (Nat.le_trans (Nat.le_of_lt hi) a.hi) (Nat.one_le_iff_ne_zero.mpr e)).1

end
end Barrier.Device

