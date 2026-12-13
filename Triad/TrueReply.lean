import Triad.TrueProbe

/-! Recomputing the prediction of p from post data requires reading
a possible successor. The true successor supplies its restored sheet,
including when the prediction asks about another start there. Every
other prediction reads an unchanged sheet at the cut. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job
universe u v w

namespace Device.Trace
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {r : Job} {n i j k q : ℕ} {f : ℕ → Job}
  {time : ℕ} {v : ℕ → Virtual W Entry} {u : ℕ → C} (T : D.Trace H f time v K n u)
include T

theorem fixed_alternative (win : Window K H n f i q) (ij : i ≤ j+2)
    (alt : Possible K (f j) r) (diff : (f (j+1)).d ≠ r.d) (jk : j ≤ k) (kq : k ≤ q) :
    D.sheet r (v k).raw = D.sheet r (v j).raw := by
  have := win.hi
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero jk]
  | succ k ih =>
    by_cases e : j=k+1
    · rw [e]
    obtain ⟨h,_,_,step⟩ := T.change (q:=k) (by omega)
    refine (T.law.fixed step (r:=r) ?_).symm.trans (ih (by omega) (by omega))
    intro t
    rcases show k=j ∨ k=j+1 ∨ j+1<k by omega with m|m|m
    · subst k
      exact (alt.disjoint h t).symm
    · subst k
      exact fun eq => diff (congrArg Box.level eq.symm)
    exact win.unused ij m (by omega) alt t h

theorem successor (jn : j < n) (alt : Possible K (f j) r) :
    D.sheet r (v (j+1)).raw = D.sheet r (v j).raw := by
  obtain ⟨h,_,_,e⟩ := T.change jn
  exact (T.law.fixed e (r:=r) (fun t => (alt.disjoint h t).symm)).symm

theorem replies (win : Window K H n f i q) (two : 2 ≤ i)
    (kq : i+k ≤ q) (R : File) :
    (D.segment H f time i (v q).raw R).replies k (D.rawSheet f v (i-2+k+1)) =
      D.lookup H (f (i-2+k)) (v (i-2+k)).raw := by
  let j := i-2+k
  have ij : i ≤ j+2 := by omega
  have := win.hi
  have act := T.walk.next j (by omega)
  funext b
  simp only [Segment.replies,segment,branch,lookup]
  cases g : D.guess (f (i-2+k)) b with
  | none => rfl
  | some r =>
    have alt := T.law.possible _ _ _ g
    by_cases eq : (f (i-2+k+1)).d=r.d
    · have agree : D.rawSheet f v (i-2+k+1) = D.sheet r (v (i-2+k)).raw := by
        have u := alt.boxes act eq
        rw [← T.successor (by omega) alt]
        simp only [rawSheet,sheet,show (f (i-2+k+1)).box = r.box from u]
      simp only [ite_eq_left eq,agree,answer]
    have same := T.fixed_alternative win ij alt eq (k:=q) (by omega) le_rfl
    simp only [ite_eq_right eq,answer,same]
    rfl

theorem metadata (win : Window K H n f i q) (ij : i ≤ j) (jk : j ≤ k) (kq : k ≤ q) :
    D.info (f j) (v k).raw = D.info (f j) (v j).raw := by
  have := win.hi
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero jk]
  | succ k ih =>
    by_cases e : j=k+1
    · rw [e]
    obtain ⟨h,_,_,step⟩ := T.change (q:=k) (by omega)
    have le := (win.part ij (show j≤k by omega) (by omega)).mono.1
    exact (T.law.light _ _ _ _ _ step _ le).symm.trans (ih (by omega) (by omega))

theorem inputs (win : Window K H n f i q) (ij : i ≤ j) (jq : j ≤ q) (m : Message) :
    D.make f time j (v q).raw (v (q+1)).R m =
      D.request j (D.info (f j) (v j).raw) (written f time v j)
        (if 2 ≤ j then written f time v (j-2) else 0) m
        (if 3 ≤ j then written f time v (j-3) else 0) := by
  unfold make
  rw [T.metadata win ij jq le_rfl,
    T.record_until win (p:=j) (by omega) (by omega) le_rfl,
    T.record_until win (p:=j-2) (by omega) (by omega) le_rfl,
    T.record_until win (p:=j-3) (by omega) (by omega) le_rfl]

theorem ask (win : Window K H n f i q) (two : 2 ≤ i) (kq : i+k ≤ q) :
    (D.segment H f time i (v q).raw (v (q+1)).R).ask k
      (D.rawSheet f v (i-2+k)) (D.rawSheet f v (i-2+k+1)) =
      D.actual H f time v (i+k) := by
  unfold Segment.ask
  rw [T.replies win two kq]
  change D.make f time (i+k) (v q).raw (v (q+1)).R (D.sent H f v (i-2+k)) = _
  rw [T.inputs win (by omega) kq]
  simp only [actual,ite_eq_left (show 2 ≤ i+k by omega),show i+k-2=i-2+k by omega]

end Device.Trace
end
end Barrier


