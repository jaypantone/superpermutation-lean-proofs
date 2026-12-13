import Triad.Stamp
import Mathlib.Tactic.Abel

/-! The scalar path check identifies the edge receiving the unit
increment. This argument also applies when two different heights
would increment the same incoming edge. -/
namespace Barrier.Marker
noncomputable section
open Timeline Timeline.Job Finset
open scoped Classical

structure Lamp where
  height : ℕ
  upper : ℕ → ℕ

def lamp (p : Job) (k : ℕ) : Lamp :=
  ⟨k,fun i => if k ≤ i then p.addr i else 0⟩

def whereAt (p : Job) (h : ℕ) : Lamp :=
  lamp p (if h=p.d then p.d+1 else h)

abbrev Lights := Lamp → Trit
def total (p : Job) (H : ℕ) (L : Lights) : Trit :=
  ∑ i ∈ Icc (p.d+1) (H+1), L (lamp p i)

def extraIn (op : ℕ) (l : Trit) := if op=2 ∨ op=3 then l else 0
def extraOut (op : ℕ) (l : Trit) := if op=1 ∨ op=2 then l else 0
def correction (op : ℕ) (l : Trit) := extraIn op l - extraOut op l

def raised (L : Lights) (e : Lamp) : Lights := fun a => if a=e then L a+1 else L a

structure Linked (H : ℕ) (p u : Job) (h : ℕ) (L R : Lights) (M N l : Trit) : Prop where
  update : R=raised L (whereAt u h)
  start : M + total p H L + extraIn p.op (L (lamp p p.d)) = 0
  finish : N + total p H R + extraOut p.op (R (lamp p p.d)) = 0
  delta : N = M - 1 + correction u.op l
  local_eq : (p.op=1 ∨ p.op=3) → l=L (lamp p p.d)

variable {H h : ℕ} {p u : Job} {L R : Lights} {M N l : Trit}

theorem higher (u : Job) {h : ℕ} (dh : u.d ≤ h) : u.d < (whereAt u h).height := by
  unfold whereAt lamp
  split <;> simp only <;> omega

theorem raised_elsewhere (L : Lights) {a b : Lamp} (ne : a≠b) :
    raised L b a = L a := by simp only [raised,ite_eq_right ne]

theorem correction_eq {c k : Trit} {j : ℕ} (e : (j=1 ∨ j=3) → c=k) :
    correction j c = correction j k := by
  by_cases u : j=1 ∨ j=3
  · rw [e u]
  by_cases t : j=2
  · simp [correction,extraIn,extraOut,t]
  simp only [correction,extraIn,extraOut,ite_eq_right (show ¬(j=2 ∨ j=3) by omega),
    ite_eq_right (show ¬(j=1 ∨ j=2) by omega)]

theorem Linked.hit (a : Linked H p u h L R M N l) (op : p.op=u.op)
    : lamp p (whereAt u h).height = whereAt u h := by
  by_contra bad
  have off (i : ℕ) : lamp p i ≠ whereAt u h := by
    intro eq
    have hi : i = (whereAt u h).height := congrArg Lamp.height eq
    rw [hi] at eq
    exact bad eq
  have eq (i : ℕ) : R (lamp p i)=L (lamp p i) := by
    rw [a.update,raised_elsewhere L (off i)]
  have no : total p H R = total p H L := sum_congr rfl (fun i _ => eq i)
  have pre := a.start
  have post := a.finish
  have delta := a.delta
  rw [← op,correction_eq a.local_eq] at delta
  rw [no,eq,delta] at post
  unfold correction at post
  have minus : (0:Trit) = -1 := by
    calc
      _ = _ := post.symm
      _ = M + total p H L + extraIn p.op (L (lamp p p.d)) - 1 := by abel
      _ = _ := by rw [pre,zero_sub]
  exact (by decide : (0:Trit) ≠ -1) minus

theorem Linked.correct_box (a : Linked H p u h L R M N l)
    (op : p.op=u.op) (d : p.d=u.d) (child : p.a=u.a)
    (rt : newR p=newR u) : p.box h=u.box h := by
  have eq := a.hit op
  have same (i : ℕ) (hi : h≤ i) : p.addr i=u.addr i := by
    by_cases t : i=u.d
    · subst i
      simpa only [Job.a,d] using child
    have k : (if h=u.d then u.d+1 else h) ≤ i := by split <;> omega
    have e := congrFun (congrArg Lamp.upper eq) i
    let s := if h=u.d then u.d+1 else h
    change (if s ≤ i then p.addr i else 0) = (if s ≤ i then u.addr i else 0) at e
    have t' : s ≤ i := k
    simpa only [ite_eq_left t'] using e
  have addr : (fun i => if h≤ i ∧ u.d≤ i then p.addr i else 0) =
      (fun i => if h≤ i ∧ u.d≤ i then u.addr i else 0) := by
    funext i
    split
    · next e => exact same i e.1
    · rfl
  simp only [newR,op] at rt
  simp only [Job.box,d,op,child,rt,addr]

end
end Barrier.Marker

