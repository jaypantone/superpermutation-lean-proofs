import Triad.Predict

/-! Layout of a physical record. A run of ones followed by a two
encodes the level, then exactly 36 base-three coordinates follow. -/
namespace Barrier.Ledger
noncomputable section
open scoped Classical

abbrev Stream := ℕ → Digit
abbrev Coordinate := Fin 3 × Bool × Fin 3 × Bool
def place (a : Coordinate) :=
  12*a.1.val + 6*a.2.1.toNat + 2*a.2.2.1.val + a.2.2.2.toNat

theorem limit (a : Coordinate) : place a < 36 := by
  obtain ⟨i,b,r,c⟩ := a
  cases b <;> cases c <;> simp only [place,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem distinct : Function.Injective place := by
  rintro ⟨i,b,r,c⟩ ⟨j,d,s,e⟩ h
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp only [place,Bool.toNat_false,Bool.toNat_true] at h <;>
    simp <;> omega

def flatten (m : Message) (a : Coordinate) : Digit :=
  if a.2.2.2 then (m a.1 a.2.1 a.2.2.1).2 else (m a.1 a.2.1 a.2.2.1).1

def body (m : Message) : Stream := fun n =>
  if h : ∃ a, place a=n then flatten m (Classical.choose h) else 0

theorem at_place (m : Message) (a : Coordinate) : body m (place a) = flatten m a := by
  unfold body
  have h : ∃ u, place u=place a := ⟨_,rfl⟩
  rw [dite_eq_left h,distinct (Classical.choose_spec h)]

theorem body_eq {m r : Message} (eq : body m = body r) : m = r := by
  have h (a : Coordinate) : flatten m a = flatten r a := by
    rw [← at_place,eq,at_place]
  funext i b j
  exact Prod.ext (h (i,b,j,false)) (h (i,b,j,true))

structure Note where
  level : ℕ
  value : Message

abbrev Record := Option Note

def code : Record → Stream
  | none => 0
  | some p => fun k => if k < p.level then 1 else
      if k = p.level then 2 else body p.value (k-(p.level+1))

theorem stop (p : Note) : code (some p) p.level = 2 := by simp [code]

theorem earlier {p : Note} {i : ℕ} (l : i < p.level) : code (some p) i = 1 := by
  simp only [code,ite_eq_left l]

theorem tail (p : Note) (j : ℕ) : code (some p) (p.level+1+j) = body p.value j := by
  simp only [code,ite_eq_right (by omega : ¬ p.level+1+j < p.level),
    ite_eq_right (by omega : ¬ p.level+1+j = p.level),Nat.add_sub_cancel_left]

theorem support (p : Note) {i : ℕ} (l : p.level+37 ≤ i) : code (some p) i = 0 := by
  rw [show i=p.level+1+(i-(p.level+1)) by omega,tail]
  unfold body
  split
  · next h =>
      obtain ⟨a,e⟩ := h
      have := limit a
      omega
  · rfl

theorem code_injective : Function.Injective code := by
  intro a b e
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some p =>
      have t := stop p
      rw [← e] at t
      exact False.elim ((by decide : (0:Digit) ≠ 2) t)
  | some p =>
    cases b with
    | none =>
      have t := stop p
      rw [e] at t
      exact False.elim ((by decide : (0:Digit) ≠ 2) t)
    | some q =>
      have bad : (1:Digit) ≠ 2 := by decide
      have eq : p.level=q.level := by
        rcases lt_trichotomy p.level q.level with h|h|h
        · exact (bad ((earlier h).symm.trans ((congrFun e p.level).symm.trans (stop p)))).elim
        · exact h
        exact (bad ((earlier h).symm.trans ((congrFun e q.level).trans (stop q)))).elim
      have v : p.value=q.value := by
        apply body_eq
        funext i
        rw [← tail p,← tail q,eq,e]
      cases p; cases q; congr

end
end Barrier.Ledger

