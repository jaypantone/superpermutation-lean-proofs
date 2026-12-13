import Triad.RootCut

/-! Literal slides from one occupied boundary to the next, stopping
before the first turn input. Use m for the cut following the last
stationary letter, so that the cut before the first never occurs. -/
namespace Barrier.Lift
open Assemble Passage
variable {α : Type} {o x : α} {D : List α} {i j n : ℕ} {r : Row α}

def span (i j t : ℕ) := if i<j then i≤t ∧ t<j else i≤t ∨ t<j

structure At (D : List α) (x : α) (i : ℕ) (r : Row α) : Prop where
  pos : 0 < i
  lim : i≤D.length
  form : r=(base D x i,0)

theorem At.cut (a : At D x i r) : List.IsRotated (put D x i) r.1 := by
  rw [a.form]
  exact put_rotate a.lim

theorem At.diff {s : Row α} (a : At D x i r) (b : At D x j s) (h : rooted o D)
    (q : ready D x) (ne : i≠j) : Different r s := by
  intro clash
  have eq := (h.put _ a.pos x).eq (h.put _ b.pos x) ((put_perm D x i).nodup_iff.mpr q)
    (a.cut.trans (clash.trans b.cut.symm))
  exact ne (same a.lim q eq b.lim).2

theorem straight (h : rooted o D) (q : ready D x) (p : 0 < i) (l : i+n≤D.length+1) :
    ∃ t, Walk (base D x i) t (base D x (i+n)) ∧ t.length=n ∧ t.Pairwise Different ∧
      ∀ r∈t, ∃ j, i≤j ∧ j < i+n ∧ At D x j r := by
  induction n generalizing i with
  | zero => exact ⟨[],.stop _,rfl,.nil,by simp⟩
  | succ n ih =>
    obtain ⟨t,path,k,b,g⟩ := ih (i:=i+1) (by omega) (by omega)
    have e : D≠[] := by obtain ⟨_,rfl⟩ := h; simp
    have atI : At D x i (base D x i,0) := ⟨p,by omega,rfl⟩
    rw [show i+n.succ=i+1+n by omega]
    refine ⟨_,.push (base_step _ _ _ e) path,by simp [k],List.pairwise_cons.mpr ⟨?_,b⟩,?_⟩
    · intro r m
      obtain ⟨j,u,_,a⟩ := g _ m
      exact atI.diff a h q (by omega)
    intro r m
    rcases List.mem_cons.mp m with rfl|v
    · exact ⟨i,le_rfl,by omega,atI⟩
    obtain ⟨j,u,w,a⟩ := g _ v
    exact ⟨j,by omega,w,a⟩

structure Slides (D : List α) (x : α) (i j : ℕ) (t : List (Row α)) : Prop where
  walk : Walk (base D x i) t (base D x j)
  size : t.length+i=j+(if j < i then D.length else 0)
  once : t.Pairwise Different
  shows : ∀ r∈t, ∃ n, span i j n ∧ At D x n r

theorem slides (h : rooted o D) (q : ready D x) (p : 0 < i) (z : 0<j)
    (l : i≤D.length) (u : j≤D.length) (ne : i≠j) :
    ∃ t, Slides D x i j t := by
  rcases lt_or_gt_of_ne ne with w|w
  · obtain ⟨t,f,e,d,r⟩ := straight h q (n:=j-i) p (by omega)
    rw [show i+(j-i)=j by omega] at f r
    refine ⟨_,f,by simp [w.not_gt];omega,d,?_⟩
    intro a m
    obtain ⟨k,b,c,y⟩ := r _ m
    exact ⟨_,by simp [span,w,b,c],y⟩
  obtain ⟨t,f,e,d,r⟩ := straight h q (n:=D.length+1-i) p (by omega)
  rw [show i+(D.length+1-i)=D.length+1 by omega] at f r
  have eq : base D x (D.length+1)=base D x 1 := by
    rw [base,base,←List.rotate_rotate,List.rotate_length]
  rw [eq] at f
  obtain ⟨v,g,a,b,c⟩ := straight h q (n:=j-1) (i:=1) (by decide) (by omega)
  rw [show 1+(j-1)=j by omega] at g c
  refine ⟨_,f.append g,by rw [List.length_append,ite_eq_left w];omega,?_,?_⟩
  · rw [List.pairwise_append]
    refine ⟨d,b,?_⟩
    intro u m v n
    obtain ⟨_,k,_,x⟩ := r _ m
    obtain ⟨_,_,y,z⟩ := c _ n
    exact x.diff z h q (by omega)
  intro u m
  rcases List.mem_append.mp m with y|y
  · obtain ⟨j,l,_,a⟩ := r _ y
    exact ⟨_,by simp [span,w.not_gt,l],a⟩
  obtain ⟨i,_,d,u⟩ := c _ y
  exact ⟨_,by simp [span,w.not_gt,d],u⟩

end Barrier.Lift

