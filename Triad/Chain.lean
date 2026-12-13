import Triad.WalkRows

/-! Head equality is the only constraint at a join. In particular the
last two symbols of a continuation may be transposed freely. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} {a u v w : List α} {s : α} {L R : Rows α} {r : Row α}

inductive Chain : List α → Rows α → List α → Prop
  | nil (u : List α) : Chain u [] u
  | cons {u : List α} {L : Rows α} (r : Row α) (t : Chain r.tail L u) :
    Chain r.head (r::L) u

theorem Chain.append (g : Chain u L v) (h : Chain v R w) : Chain u (L++R) w := by
  induction g with
  | nil => exact h
  | cons r _ ih => exact .cons r (ih h)

theorem Chain.between (g : Chain u L v) (r t : Row α) (e : r.tail=u) (f : v=t.head) :
    RowTrailCompatible r (L++[t]) := by
  induction g generalizing r with
  | nil => exact ⟨e.trans f,trivial⟩
  | cons w _ ih => exact ⟨e,ih w rfl f⟩

theorem Chain.closed (g : Chain u L u) (p : L≠[]) : ClosedTrail L := by
  cases g with
  | nil => contradiction
  | cons r h => exact Transport.closedTrail_of_pathRunsTo (h.between r r rfl rfl)

def emitRow (s : α) (r : Passage.Row α) : Row α := ⟨r.1,s,r.1.length-r.2⟩

theorem step_tail {q : ℕ} (s : α) (e : Passage.Step u q v) :
    (emitRow s (u,q)).tail=Passage.head v := by
  have g := Passage.compatible e
  unfold Passage.tail Passage.head at g
  rw [List.length_rotate,←rot_rotate] at g
  exact g

theorem step_perm {q : ℕ} (e : Passage.Step u q v) : u.Perm v := by
  cases e with
  | slide x H y =>
    exact List.perm_middle.symm
  | turn H a b x =>
    have t : (H++[a,b,x]).Perm (x::(H++[a,b])) := by
      simpa using (List.perm_middle (l₁:=H++[a,b]) (l₂:=[]) (a:=x))
    exact t.trans (List.Perm.cons x ((List.Perm.swap b a []).append_left H))

theorem step_width {q : ℕ} (e : Passage.Step u q v) : q=0 ∨ q=2 := by
  cases e <;> simp

def lawful (a : List α) (s : α) := 3≤a.length ∧ a.Nodup ∧ s∉a

variable {t : List (Passage.Row α)}

theorem walk_chain (s : α) (h : Passage.Walk u t v) :
    Chain (Passage.head u) (t.map (emitRow s)) (Passage.head v) := by
  induction h with
  | stop => exact .nil _
  | push e _ ih => exact .cons _ (by rw [step_tail s e];exact ih)

theorem walk_perm (h : Passage.Walk u t v) : u.Perm v := by
  induction h with
  | stop => exact .refl _
  | push e _ ih => exact (step_perm e).trans ih

theorem walk_base (h : Passage.Walk u t v) (g : lawful a s) (p : u.Perm a) :
    BasedOn a s (t.map (emitRow s)) := by
  induction h with
  | stop => simp [BasedOn]
  | @push u v w q t e _ ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl|b
    · have := p.length_eq
      have := g.1
      have := step_width e
      refine ⟨⟨p.nodup_iff.mpr g.2.1,fun y => g.2.2 (p.mem_iff.mp y),?_,?_⟩,p,rfl,?_⟩
      all_goals simp only [emitRow]; omega
    exact ih ((step_perm e).symm.trans p) _ b

theorem walk_bill (h : Passage.Walk u t v) (g : 3≤u.length) (s : α) :
    tax (t.map (emitRow s))=(t.map Prod.snd).sum := by
  induction h with
  | stop => rfl
  | push e _ ih =>
    have l := (step_perm e).length_eq
    have q := step_width e
    simp only [tax,List.map_cons,List.sum_cons,Row.charge,emitRow]
    unfold tax at ih
    rw [ih (by omega)]
    omega

end Barrier.Assemble

