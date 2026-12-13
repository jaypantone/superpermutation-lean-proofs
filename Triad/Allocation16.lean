import Triad.HookFamily

/-! Allocate the hook families independently over the pending orders.
The exact number left at width sixteen follows by deletion, without
choosing a canonical cut for the rest. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type} [DecidableEq α] {q A : ℕ} {a xs : List α} {s : α}
  {rs us ds : Rows α} {r : Row α}

def Above (a xs : List α) (s : α) (q A : ℕ) (d : List α) :=
  ∃ v : Rows α, BasedOn (xs++a) s v ∧ HookFamily q v ∧ DistinctBlocks v ∧
    v.length=A ∧ ∀ t∈v, CyclicEq d (restrictTo a t.base)

def Pick (a xs : List α) (s : α) (q A : ℕ) (ds : Rows α) :=
  ∀ r ∈ ds, Above a xs s q A r.base

structure Space (a xs : List α) (s : α) (q A : ℕ) (ds rs us : Rows α) : Prop where
  rows : BasedOn (xs++a) s rs
  hold : BasedOn (xs++a) s us
  family : HookFamily q rs
  count : rs.length=ds.length*A
  left : (grow xs ds).length=rs.length+us.length
  cover : ∀ x, Rep (grow xs ds) x → Rep rs x ∨ Rep us x

omit [DecidableEq α] in
theorem Space.add {d' r' u' : Rows α} (h : Space a xs s q A ds rs us)
    (g : Space a xs s q A d' r' u') :
    Space a xs s q A (ds++d') (rs++r') (us++u') := by
  refine ⟨base_add h.rows g.rows,base_add h.hold g.hold,h.family.append g.family,?_,?_,?_⟩
  · rw [List.length_append,List.length_append,h.count,g.count,Nat.add_mul]
  · rw [grow_sum,List.length_append,List.length_append,List.length_append,h.left,g.left]
    omega
  intro x e
  rw [grow_sum,Rep.append] at e
  rw [Rep.append,Rep.append]
  rcases e with l|l
  · exact (h.cover _ l).imp Or.inl Or.inl
  exact (g.cover _ l).imp Or.inr Or.inr

theorem choose_one (p : Fresh a s xs) (b : BasedOn a s [r]) (h : Above a xs s q A r.base) :
    ∃ v u, Space a xs s q A [r] v u := by
  obtain ⟨v,g,l,d,e,above⟩ := h
  have ref := p.refine b g (fun t m => ⟨_,List.mem_cons_self,above _ m⟩)
  obtain ⟨us,f,count,c⟩ := ref.reserve d
  exact ⟨_,_,g,fun t m => p.base b _ (f _ m),l,by simp [e],count,c⟩

theorem choose_all (p : Fresh a s xs) (b : BasedOn a s ds) (h : Pick a xs s q A ds) :
    ∃ v u, Space a xs s q A ds v u := by
  induction ds with
  | nil =>
    refine ⟨[],[],by simp [BasedOn],by simp [BasedOn],HookFamily.nil _,by simp,
      by simp [grow_nil],?_⟩
    simp [grow_nil,Rep]
  | cons r ds ih =>
    obtain ⟨v,u,g⟩ := choose_one p (r:=r) (fun _ m => b _
      (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp m)))) (h _ List.mem_cons_self)
    obtain ⟨w,y,d⟩ := ih (fun _ m => b _ (List.mem_cons_of_mem _ m))
      (fun _ m => h _ (List.mem_cons_of_mem _ m))
    exact ⟨_,_,g.add d⟩

omit [DecidableEq α] in
theorem Space.remaining {Z : ℕ} (h : Space a xs s q A ds rs us)
    (p : Fresh a s xs) (b : BasedOn a s ds) (e : Ext.ext a.length xs.length=A+Z) :
    us.length=ds.length*Z := by
  have g := h.left
  rw [(p.mult b).1,h.count,e,Nat.mul_comm (A+Z),Nat.mul_add] at g
  omega

end Barrier.Assemble

