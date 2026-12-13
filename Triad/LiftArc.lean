import Triad.TurnWalk

/-! A single full run. The length exceeds the distance between the
first residents by exactly the charge, even for a final run of a path. -/
namespace Barrier.Lift
open Assemble Passage
variable {α : Type} {o x a b : α} {D P R Q : List α} {r s : Row α} {i j n : ℕ}

theorem omitted (ne : i≠j) : ¬span i j j := by unfold span; split <;> omega

theorem At.beforeTurn (p : rooted o P) (d : ready (frame P a R b Q) x)
    (t : At (frame P a R b Q) x n r) (f : Face P a R b x Q s)
    (e : List.IsRotated r.1 s.1) : n=second P R := by
  obtain ⟨_,U,V,rfl,g⟩ := f
  have a' := ((p.append _).put _ t.pos x).eq (p.append _)
    ((put_perm _ _ _).nodup_iff.mpr d) (t.cut.trans (e.trans g.symm))
  have eq : put (frame P a (U++V) b Q) x n=(P++[a]++U++[b]++V)++x::Q := by
    simpa only [frame,showTurn,List.append_assoc,List.cons_append,List.nil_append] using a'
  have h := congrArg List.length
    (Gap.same_deletion eq ((put_perm _ _ _).nodup_iff.mpr d)).1
  simp only [List.length_take,Nat.min_eq_left t.lim,List.length_append,List.length_singleton] at h
  simp only [second,List.length_append]; omega

def Input (P : List α) (a : α) (R : List α) (b x : α) (Q : List α) (i : ℕ)
    (r : Row α) :=
  (∃ j, span i (second P R) j ∧ At (frame P a R b Q) x j r) ∨ Face P a R b x Q r

structure Arc (P : List α) (a : α) (R : List α) (b x : α) (Q : List α) (i : ℕ)
    (t : List (Row α)) : Prop where
  walk : Walk (base (frame P a R b Q) x i) t (base (frame P b R x Q) a (first P))
  size : t.length+i=first P+2*(R.length+1)+
    (if second P R < i then (frame P a R b Q).length else 0)
  tax : (t.map Prod.snd).sum=2*(R.length+1)
  once : t.Pairwise Different
  shows : ∀ r∈t, Input P a R b x Q i r

theorem tax_of {t : List (Row α)} {c : ℕ} (e : ∀ r∈t, r.2=c) :
    (t.map Prod.snd).sum=t.length*c := by
  induction t with
  | nil => simp
  | cons v t ih =>
    rw [List.map_cons,List.sum_cons,e _ List.mem_cons_self,ih (fun _ m => e _
      (List.mem_cons_of_mem _ m)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem arc (p : rooted o P) (d : ready (frame P a R b Q) x)
    (pos : 0 < i) (lim : i≤(frame P a R b Q).length)
    (ne : i≠second P R) : ∃ t, Arc P a R b x Q i t := by
  obtain ⟨u,h⟩ := slides (D:=frame P a R b Q) (p.append _) d pos
    (by unfold second;omega) lim (by simp [frame,second];omega) ne
  obtain ⟨v,g⟩ := turns p d
  have w := g.walk
  rw [← before,← after] at w
  refine ⟨_,h.walk.append w,?_,?_,?_,?_⟩
  · have e := h.size
    rw [List.length_append,g.size,first]
    unfold second at *
    omega
  · have e (r) (m : r∈u) : r.2=0 := by
      obtain ⟨_,_,_,_,eq⟩ := h.shows _ m
      rw [eq]
    rw [List.map_append,List.sum_append,tax_of e,tax_of (fun _ y => (g.shows _ y).1),g.size]
    ring
  · rw [List.pairwise_append]
    refine ⟨h.once,g.once,?_⟩
    intro r y s j clash
    obtain ⟨l,t,x⟩ := h.shows _ y
    exact omitted ne (x.beforeTurn p d (g.shows _ j) clash ▸ t)
  intro r e
  exact (List.mem_append.mp e).imp (h.shows _) (g.shows _)

end Barrier.Lift

