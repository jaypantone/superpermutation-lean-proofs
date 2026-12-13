import Triad.Residue

/-! The sign bit, written with the deleted letter first. Moving that
letter to the front changes the parity by its original index. -/
namespace Barrier.Gap.Labels

variable {α : Type*} (L : Labels α)

def below (x : α) : List α → ℕ
  | [] => 0
  | y::w => (if L.label y<L.label x then 1 else 0)+below x w

def invs : List α → ℕ
  | [] => 0
  | x::w => L.below x w+invs w

def sign (x : α) (w : List α) := L.invs (x::w)%2

theorem front (x : α) (s u : List α) (live : x∉s) :
    L.sign x (s++u)=(L.invs (s++x::u)+s.length)%2 := by
  unfold sign
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.mem_cons,not_or] at live
    have ne : L.label x≠L.label a := fun e => live.1 (L.unique e)
    have move (w : List α) : L.below a (s++x::w)=L.below a (s++w)+
        (if L.label x<L.label a then 1 else 0) := by
      clear ih live
      induction s with
      | nil => simp [below,add_comm]
      | cons b s ih => simp only [List.cons_append,below,ih]; omega
    have k := ih live.2
    rw [invs] at k
    simp only [List.cons_append,List.length_cons,invs,below,move]
    split_ifs <;> omega

theorem turn (x a b : α) (s u : List α) (hx : x∉s++[a,b]) (ha : a∉s) :
    L.sign x (s++a::b::u)=L.sign a (s++b::x::u) := by
  have p := L.front x _ u hx
  have q := L.front a _ (b::x::u) ha
  simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
    List.length_cons,List.length_nil] at p
  rw [p,q]
  omega

theorem separation {x y : α} {s m u : List α}
    (hx : x∉s) (hy : y∉s++x::m)
    (e : L.sign x (s++m++y::u)=L.sign y (s++x::m++u)) :
    m.length%2=1 := by
  have p := L.front x _ (m++y::u) hx
  have q := L.front y _ u hy
  rw [List.append_assoc] at e
  rw [p,q] at e
  simp only [List.append_assoc,List.cons_append,List.length_append,List.length_cons] at e
  omega

end Barrier.Gap.Labels

