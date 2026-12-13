import Triad.Probe

/-! Forward replay from a cut. The first two boxes are a home D,C pair.
The controller indexed by i builds the request at i+2. Alternative
successors are represented by a frozen answer, or by a new start on the
actual next array. Thus even alternative starts in that array read its
restored summary. -/
namespace Barrier
noncomputable section

abbrev Alternative := ℕ ⊕ Tests

structure Segment (C : Type*) where
  H : ℕ
  box : ℕ → Probe C
  branch : ℕ → ℕ → Alternative
  make : ℕ → Message → C

namespace Segment
variable {C : Type*} (P : Segment C)

def replies (i : ℕ) (s : Sheet) : Answers := fun b =>
  match P.branch i b with
  | .inl g => tests s.grade s.mass g P.H
  | .inr fixed => fixed

def ask (i : ℕ) (a b : Sheet) : C :=
  P.make i (prediction a.grade (P.box i).g P.H (P.replies i b))

def buffer : ℕ → Sheet × Sheet
  | 0 => ((P.box 0).restore (P.make 0 0), (P.box 1).restore (P.make 0 0))
  | i+1 =>
    let old := buffer i
    (old.2,(P.box (i+2)).restore (P.ask i old.1 old.2))

def decode (n : ℕ) : C := P.ask n (P.buffer n).1 (P.buffer n).2

theorem advance (i : ℕ) :
    P.buffer (i+1) = ((P.buffer i).2,(P.box (i+2)).restore (P.decode i)) := rfl

variable {P}

theorem ask_ok {i : ℕ} {a b d e : Sheet}
    (x : Equivalent a d (P.box i).g P.H)
    (y : Equivalent b e (P.box (i+1)).g P.H) :
    P.ask i a b = P.ask i d e := by
  have h : P.replies i b = P.replies i e := by
    funext j
    unfold replies
    cases P.branch i j with
    | inl s => exact y.toward s
    | inr _ => rfl
  unfold ask
  rw [h,x.own]

/-- Conditions on an actual history *before* the last job to decode.
In particular no trial or grade at the current job n+2 is supplied. -/
structure History (P : Segment C) (s : ℕ → Sheet) (c : ℕ → C) (n : ℕ) : Prop where
  first : (P.box 0).g = (P.box 0).b
  second : (P.box 1).g = (P.box 1).b
  probe : ∀ i, i < n+2 → ∃ k, (P.box i).Actual (c i) (s i) k P.H
  use : ∀ i, i < n → P.ask i (s i) (s (i+1)) = c (i+2)

variable {s : ℕ → Sheet} {c : ℕ → C} {n : ℕ}

theorem History.replay (hist : History P s c n) {m : ℕ} (mn : m ≤ n) :
    Equivalent (s m) (P.buffer m).1 (P.box m).g P.H ∧
    Equivalent (s (m+1)) (P.buffer m).2 (P.box (m+1)).g P.H ∧
    P.ask m (s m) (s (m+1)) = P.decode m := by
  induction m with
  | zero =>
    obtain ⟨_,x⟩ := hist.probe 0 (by omega)
    obtain ⟨_,y⟩ := hist.probe 1 (by omega)
    have a := x.sound_seed hist.first (P.make 0 0)
    have b := y.sound_seed hist.second (P.make 0 0)
    exact ⟨a,b,ask_ok (P:=P) (i:=0) a b⟩
  | succ m ih =>
    obtain ⟨_,b,e⟩ := ih (by omega)
    obtain ⟨_,z⟩ := hist.probe (m+2) (by omega)
    have eq := e.symm.trans (hist.use m mn)
    have d := z.sound
    rw [← eq] at d
    exact ⟨b,d,ask_ok (P:=P) (i:=m+1) b d⟩

theorem History.correct (hist : History P s c n) :
    P.ask n (s n) (s (n+1)) = P.decode n :=
  (hist.replay (Nat.le_refl n)).2.2

/-- The fields needed through the current request. Restoration functions
are compared only for the preceding jobs. Probe.congr discharges this
part by comparing even smaller sets of data. -/
structure Same (P Q : Segment C) (n : ℕ) : Prop where
  top : P.H = Q.H
  restore : ∀ i, i < n+2 → ∀ cmd, (P.box i).restore cmd = (Q.box i).restore cmd
  start : ∀ i, i ≤ n → (P.box i).g = (Q.box i).g
  branch : ∀ i, i ≤ n → P.branch i = Q.branch i
  make : ∀ i, i ≤ n → P.make i = Q.make i

variable {Q : Segment C}

theorem Same.ask_eq (h : Same P Q n) {i : ℕ} (il : i ≤ n) (x y : Sheet) :
    P.ask i x y = Q.ask i x y := by
  have r : P.replies i y = Q.replies i y := by
    funext b
    unfold replies
    rw [h.branch _ il,h.top]
  unfold ask
  rw [r,h.start _ il,h.make _ il,h.top]

theorem Same.buffers (h : Same P Q n) {i : ℕ} (il : i ≤ n) :
    P.buffer i = Q.buffer i := by
  induction i with
  | zero =>
    rw [buffer,buffer,h.make _ il,h.restore 0 (by omega),h.restore 1 (by omega)]
  | succ i ih =>
    have b := ih (by omega)
    rw [advance,advance]
    unfold decode
    rw [b,h.ask_eq (by omega : i ≤ n),h.restore _ (by omega)]

theorem Same.independent (h : Same P Q n) : P.decode n = Q.decode n := by
  unfold decode
  rw [h.buffers (Nat.le_refl n),h.ask_eq (Nat.le_refl n)]

theorem History.request_on_post (hist : History P s c n) (agree : Same P Q n) :
    P.ask n (s n) (s (n+1)) = Q.decode n :=
  hist.correct.trans agree.independent

end Segment
end
end Barrier
