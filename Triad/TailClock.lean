import Triad.Counter
import Triad.Stamp

/-! The three clearing jobs followed by two jobs per counter chunk.
Intermediate states at all cuts use the full counter, with a redundant
copy only at the midpoint of a chunk. -/
namespace Barrier.Tail
open Marker Clock

def length (k : ℕ) := 3+2*k
def commit (i : ℕ) := 4≤ i ∧ i%2=0
instance (i : ℕ) : Decidable (commit i) := by unfold commit; infer_instance

def radix (A i : ℕ) := A^((i-4)/2)
def forward (A i x : ℕ) := if commit i then add A (radix A i) x else x
def backward (A i y : ℕ) := if commit i then sub A (radix A i) y else y
def carryOut (A i x : ℕ) (s : Signature) :=
  if commit i then applyCopy A (radix A i) x (s.count,s.terminal) else x

def boundary (A i x : ℕ) := advance A x ((i-3)/2)

def signature (k A K i x : ℕ) (l : Trit) : Signature :=
  if commit i then ⟨chunk A (radix A i) x,carry (radix A i) x,0⟩
  else ⟨if i=0 then K else 0,0,if i=length k then l else 0⟩

def kind (k i : ℕ) := if i=0 ∨ i=length k then 0 else i+2
def face (H k i t : ℕ) : Face := ⟨t,kind k i,H⟩

variable {k i j A H : ℕ}

theorem forward_step (A i x : ℕ) : boundary A (i+1) x = forward A i (boundary A i x) := by
  unfold boundary forward
  split
  · next e =>
      unfold commit at e
      rw [show (i+1-3)/2=(i-3)/2+1 by omega,advance,radix,show (i-4)/2=(i-3)/2 by omega]
  next e =>
    unfold commit at e
    rw [show (i+1-3)/2=(i-3)/2 by omega]

theorem complete (pos : 0<A) (x : ℕ) (lt : x<A^k) :
    boundary A (length k) x = (x+1)%(A^k) := by
  rw [boundary,show (length k-3)/2=k by unfold length; omega,tick pos lt]

theorem realized (k A K i x : ℕ) (l : Trit) :
    carryOut A i x (signature k A K i x l)=forward A i x := by
  unfold carryOut signature forward
  split <;> rfl

theorem reverse (pos : 0<A) (i x : ℕ) : backward A i (forward A i x) = x := by
  unfold forward backward
  split
  · exact undo (Nat.pow_pos pos) pos _
  rfl

theorem prescribed (pos : 0<A) (i y : ℕ) : forward A i (backward A i y)=y := by
  unfold forward backward
  split
  · exact redo (Nat.pow_pos pos) pos _
  rfl

theorem source_inj (hi : i < length k) (hj : j < length k)
    (e : kind k i=kind k j) : i=j := by
  unfold kind at e
  split_ifs at e <;> omega

theorem target_inj
    (e : kind k (i+1)=kind k (j+1)) : i=j := by
  unfold kind at e
  split_ifs at e <;> simp_all only [false_or] <;> omega

theorem changes (i k : ℕ) : kind k i ≠ kind k (i+1) := by
  unfold kind length
  split_ifs <;> simp_all only [false_or] <;> omega

theorem separates (i k : ℕ) :
    (3 ≤ kind k i ∨ 3 ≤ kind k (i+1)) := by
  unfold kind length
  split_ifs <;> simp_all only [false_or] <;> omega

end Barrier.Tail

