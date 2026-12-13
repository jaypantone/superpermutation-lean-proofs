import Triad.GapDelta

/-! Signed changes of a single gap. The labels are positive and
injective. The digit function may depend arbitrarily on the gap. -/
namespace Barrier.Gap
variable {α : Type*}

structure Labels (α : Type*) where
  size : ℤ
  label : α → ℤ
  positive : ∀ x, 0 < label x
  bound : ∀ x, label x ≤ size
  unique : Function.Injective label

namespace Labels
variable (L : Labels α) (d : α → Hue)

theorem nz (x : α) : L.label x≠0 := by have := L.positive x; omega

def head (c : Hue) : List α → ℤ
  | [] => 0
  | x::u => if d x=c then L.label x else head c u

def columns (w : List α) : Heads := fun c => L.head d c w

def total : List α → ℤ
  | [] => 0
  | x::u => L.label x + total u

def weight (w : List α) : ℤ := L.total w-exempt (L.columns d w)
def delta (s : List α) (x : α) (u : List α) := L.weight d (s++x::u)-L.weight d (s++u)

variable {L d} {x y : α} {s u w : List α} {c : Hue}

theorem head_witness (h : L.head d c w≠0) :
    ∃ x ∈ w, d x=c ∧ L.head d c w=L.label x := by
  induction w with
  | nil => exact (h rfl).elim
  | cons x w ih =>
    by_cases e : d x=c
    · exact ⟨x,List.mem_cons_self,e,by rw [head,ite_eq_left e]⟩
    rw [head,ite_eq_right e] at h
    obtain ⟨y,m,d',v⟩ := ih h
    exact ⟨y,List.mem_cons_of_mem _ m,d',by rw [head,ite_eq_right e,v]⟩

theorem head_live (L : Labels α) (h : x ∈ w) (e : d x=c) : L.head d c w≠0 := by
  induction w with
  | nil => contradiction
  | cons y w ih =>
    rw [head]
    split
    · exact (L.nz y)
    next ne =>
      rcases List.mem_cons.mp h with rfl|m
      · contradiction
      exact ih m

theorem head_push (L : Labels α) (d : α → Hue) (s u : List α) (c : Hue) :
    L.head d c (s++u) = if L.head d c s=0 then L.head d c u else L.head d c s := by
  induction s with
  | nil => simp [head]
  | cons x s ih =>
    by_cases e : d x=c
    · simp [head,e,(L.nz x)]
    simp only [List.cons_append,head,ite_eq_right e,ih]

theorem without (L : Labels α) (d : α → Hue) (s : List α) (x : α) (u : List α)
    (c : Hue) (ne : c≠d x) : L.columns d (s++x::u) c=L.columns d (s++u) c := by
  simp only [columns,head_push,head,ite_eq_right ne.symm]

theorem equal_total (L : Labels α) (s : List α) (x : α) (u : List α) :
    L.total (s++x::u) = L.total (s++u)+L.label x := by
  induction s with
  | nil => simp only [List.nil_append,total]; omega
  | cons y s ih => simp only [List.cons_append,total,ih]; omega

theorem formula (L : Labels α) (d : α → Hue) (s : List α) (x : α) (u : List α) :
    L.delta d s x u=effect (L.columns d (s++x::u)) (L.columns d (s++u)) (L.label x) := by
  rw [delta,weight,weight,effect,equal_total]
  omega

theorem nonfirst (h : L.head d (d x) s≠0) : L.delta d s x u=L.label x := by
  have eq : L.columns d (s++x::u)=L.columns d (s++u) := by
    funext j
    by_cases e : j=d x
    · subst j
      simp only [columns,head_push,ite_eq_right h]
    exact L.without d s x u j e
  rw [formula,eq,effect]
  omega

theorem own (h : L.head d (d x) s=0) :
    L.columns d (s++x::u) (d x)=L.label x := by simp [columns,head_push,h,head]

theorem signed_change (L : Labels α) (d : α → Hue) (s : List α) (x : α) (u : List α) :
    ∃ y ∈ s++x::u, L.delta d s x u=L.label y ∨ L.delta d s x u= -L.label y := by
  by_cases easy : L.delta d s x u=L.label x
  · exact ⟨x,by simp,Or.inl easy⟩
  have z : L.head d (d x) s=0 := by
    by_contra ne
    exact easy (nonfirst ne)
  have col := own (u:=u) z
  have e := L.without d s x u
  rw [formula] at easy ⊢
  by_cases b : L.columns d (s++u) (d x)=0
  · obtain ⟨j,k,h⟩ := (absent e col (L.nz x) b).resolve_left easy
    obtain ⟨y,m,_,v⟩ := head_witness k
    exact ⟨y,m,by unfold columns at h; rwa [v] at h⟩
  have a := (replacement e col (L.nz x) b).resolve_left easy
  obtain ⟨y,m,_,v⟩ := head_witness b
  have l : y∈s++x::u := by
    rcases List.mem_append.mp m with t|t <;> simp [t]
  exact ⟨y,l,Or.inl (a.trans v)⟩

theorem replacement_if (h : y∈u) (same : d y=d x)
    (eq : L.delta d s x u=L.label y) (ne : x≠y) :
    L.head d (d x) u=L.label y := by
  have different : L.delta d s x u≠L.label x := fun p => ne (L.unique (p.symm.trans eq))
  have z : L.head d (d x) s=0 := by
    by_contra e
    exact different (nonfirst e)
  have fresh : L.columns d (s++u) (d x)≠0 :=
    L.head_live (List.mem_append_right _ h) same
  rw [formula] at different eq
  have r := (replacement (L.without d s x u) (own z) (L.nz x) fresh).resolve_left different
  have v := r.symm.trans eq
  simpa only [columns,head_push,z,ite_true] using v

theorem pair (L : Labels α) (h : d x≠d y) : L.weight d [x,y]=0 := by
  rcases (by decide : ∀ i : Hue, i=0 ∨ i=1 ∨ i=2) (d x) with a|a|a <;>
    rcases (by decide : ∀ i : Hue, i=0 ∨ i=1 ∨ i=2) (d y) with b|b|b <;>
    simp [weight,columns,head,total,exempt,a,b,(L.nz x),(L.nz y)] at h ⊢ <;> omega

end Labels
end Barrier.Gap

