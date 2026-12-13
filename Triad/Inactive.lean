import Triad.Sign

/-! The six inactive-gap bits. Difference of the two position sums
detects the only possible ambiguity within a digit. -/
namespace Barrier.Gap
variable {α : Type*} (d : α → Hue) (c : Hue)

def hit (x : α) := if d x=c then 1 else 0

def count : List α → ℕ
  | [] => 0
  | x::w => hit d c x+count w

/-- Positions numbered starting at one. -/
def positions : List α → ℕ
  | [] => 0
  | x::w => count d c (x::w)+positions w

theorem count_append (s w : List α) : count d c (s++w)=count d c s+count d c w := by
  induction s with
  | nil => simp [count]
  | cons a s ih => simp only [List.cons_append,count,ih]; omega

theorem positions_append (s w : List α) :
    positions d c (s++w)=positions d c s+s.length*count d c w+positions d c w := by
  induction s with
  | nil => simp [positions]
  | cons a s ih =>
    simp only [List.cons_append,List.length_cons,positions,ih,count,count_append,Nat.succ_mul]
    omega

variable {d c} {s m u : List α} {x y : α} {L : Labels α}

theorem equal_digit (same : ∀ c, count d c (s++m++y::u)%2=count d c (s++x::m++u)%2) :
    d y=d x := by
  have z := same (d x)
  by_contra ne
  simp only [count_append,count,hit,ite_true,ite_eq_right ne] at z
  omega

theorem no_between (value : L.head d c (m++y::u)=L.label y) (absent : y∉m) : count d c m=0 := by
  by_cases occurs : L.head d c m=0
  · clear value
    induction m with
    | nil => rfl
    | cons a m ih =>
      by_cases yes : d a=c
      · rw [Labels.head,ite_eq_left yes] at occurs
        exact (L.nz a occurs).elim
      rw [Labels.head,ite_eq_right yes] at occurs
      simp only [count,hit,ite_eq_right yes,zero_add]
      exact ih (fun h => absent (List.mem_cons_of_mem _ h)) occurs
  rw [Labels.head_push,ite_eq_right occurs] at value
  obtain ⟨a,h,_,e⟩ := Labels.head_witness occurs
  have eq := L.unique (e.symm.trans value)
  exact (absent (eq ▸ h)).elim

theorem position_detect (same : d y=d x) (gap : count d (d x) m=0)
    (test : positions d (d x) (s++m++y::u)%2=positions d (d x) (s++x::m++u)%2) :
    m.length%2=0 := by
  simp only [List.append_assoc,List.cons_append,positions_append,positions,
    count_append,count,hit,same,ite_true,gap,zero_add,Nat.mul_add,Nat.mul_one] at test
  omega

theorem inactive (ne : x≠y) (absent : y∉m)
    (odd : m.length%2=1)
    (erase : L.weight d (s++m++y::u)=L.weight d (s++x::m++u))
    (same : ∀ c, count d c (s++m++y::u)%2=count d c (s++x::m++u)%2)
    (test : ∀ c, positions d c (s++m++y::u)%2=positions d c (s++x::m++u)%2) :
    False := by
  have e := equal_digit same
  have last : L.delta d (s++x::m) y u=L.label y :=
    Labels.nonfirst (L.head_live (x:=x) (by simp) e.symm)
  have first : L.delta d s x (m++y::u)=L.label y := by
    rw [← last,Labels.delta,Labels.delta,← List.append_assoc s m (y::u),erase,
      List.append_assoc s (x::m) (y::u),List.cons_append]
  have leading := Labels.replacement_if (by simp : y∈m++y::u) e first ne
  have clear := no_between leading absent
  have := position_detect e clear (test (d x))
  omega

end Barrier.Gap

