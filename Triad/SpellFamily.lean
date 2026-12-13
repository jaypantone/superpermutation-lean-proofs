import Triad.ContourSpelling

namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} {rs vs : Rows α} {a x y : List α} {s z : α} {h i j : ℕ}

theorem Shows.transfer (u : Shows rs x) (p : vs.Perm rs) : Shows vs x :=
  fun _ m => u _ (p.mem_iff.mp m)

theorem Shows.combine {w : List α} (u : Shows rs x) (v : Shows vs y)
    (ax : x.IsInfix w) (by' : y.IsInfix w) : Shows (rs++vs) w := by
  intro r m p e
  rcases List.mem_append.mp m with m|m
  · exact (u r m p e).trans ax
  exact (v r m p e).trans by'

theorem Spells.nil : Spells ([] : Rows α) 0 := ⟨[],by simp [Shows],le_rfl⟩

theorem Spells.mono (p : Spells rs i) (e : i≤j) : Spells rs j := by
  obtain ⟨_,x,l⟩ := p
  exact ⟨_,x,l.trans e⟩

theorem Spells.append (p : Spells rs i) (q : Spells vs j) : Spells (rs++vs) (i+j) := by
  obtain ⟨x,m,l⟩ := p
  obtain ⟨y,d,g⟩ := q
  exact ⟨x++y,m.combine d (List.prefix_append _ _).isInfix (List.suffix_append _ _).isInfix,
    by rw [List.length_append]; omega⟩

theorem Spells.many {β : Type} (b : List β) (f : β → Rows α)
    (p : ∀ k ∈ b, Spells (f k) i) : Spells (b.flatMap f) (b.length*i) := by
  induction b with
  | nil => simpa using (nil (α:=α))
  | cons a b ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (p _ List.mem_cons_self).append (ih (fun k l => p _ (List.mem_cons_of_mem _ l)))

theorem fee_append (h : ℕ) (r q : Rows α) : fee h (r++q)=fee h r+fee h q := by
  simp only [fee,List.map_append,List.sum_append,List.length_append,Nat.mul_add]
  omega

theorem fee_perm (h : ℕ) (e : rs.Perm vs) : fee h rs=fee h vs := by
  rw [fee,fee,e.length_eq,(e.map Row.visible).sum_eq]

theorem pay (l : 1≤h) (ts : List (Rows α)) (c : ∀ t∈ts, ClosedTrail t)
    (ok : sizes h ts.flatten) : Spells ts.flatten (fee h ts.flatten + h*ts.length) := by
  induction ts with
  | nil => simpa [fee] using (Spells.nil (α:=α))
  | cons t ts ih =>
    rw [List.flatten_cons] at ok ⊢
    have p := one_cost (c _ List.mem_cons_self)
      (fun r m => ok r (List.mem_append_left _ m)) l
    have q := ih (fun u m => c u (List.mem_cons_of_mem _ m))
      (fun r m => ok r (List.mem_append_right _ m))
    refine (p.append q).mono ?_
    rw [fee_append,List.length_cons,Nat.mul_succ]
    omega

theorem Closed.pay (c : Closed rs j) (l : 1≤h) (ok : sizes h rs) :
    Spells rs (fee h rs+h*j) := by
  obtain ⟨ts,d,e,g⟩ := c
  obtain ⟨x,v,b⟩ := Assemble.pay l ts d (fun r m => ok _ (e.mem_iff.mp m))
  rw [fee_perm h e] at b
  exact ⟨_,v.transfer e.symm,b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ g) _)⟩

theorem price_of_rows (b : BasedOn a s rs) (z : α) (l : a.length=h+1) :
    fee h (Completion.packingRows rs z)=Cost.price h*rs.length+(rs.map Row.charge).sum := by
  have ok (r) (m : r∈rs) := And.intro (b _ m).1 ((b _ m).2.1.length_eq.trans l)
  rw [fee,Completion.packingRows_visible_sum _ _ ok,Completion.packingRows_length _ _ ok]
  unfold Cost.price
  ring

theorem Closed.spell (c : Closed rs j) (b : BasedOn a s rs) (l : a.length=h+1)
    (size : 2≤h) (fresh : z∉a) (diff : z≠s) :
    Spells (Completion.packingRows rs z)
      (Cost.price h*rs.length+(rs.map Row.charge).sum+h^2*j) := by
  have ok : sizes h (Completion.packingRows rs z) := by
    intro r e
    obtain ⟨v,d⟩ := Completion.packingRows_valid b fresh diff _ e
    exact ⟨v.2.2.1,by omega⟩
  have w := (c.complete z (by omega) (normal b)).pay (by omega) ok
  rw [price_of_rows b z l,l,Nat.add_sub_cancel,show h*(j*h)=h^2*j by ring] at w
  exact w

end Barrier.Assemble

