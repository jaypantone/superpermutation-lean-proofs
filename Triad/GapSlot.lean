import Triad.GapWord

namespace Barrier.Lift
variable {α : Type} {g : ℕ} {A : Plan α g} {W Z : Gaps α g}
  {i j : Fin g} {u v : List α} {x : α} {m n : ℕ}

def offset (A : Plan α g) (W : Gaps α g) (i : Fin g) (n : ℕ) :=
  (left A W i).length+n

def AtGap (A : Plan α g) (W : Gaps α g) (i : Fin g) (m : ℕ) :=
  ∃ n≤(W i).length, m=offset A W i n

theorem inside (A : Plan α g) (W : Gaps α g) (i : Fin g) {n : ℕ} (l : n≤(W i).length) :
    AtGap A W i (offset A W i n) := ⟨n,l,rfl⟩

theorem AtGap.bounds (p : AtGap A W i m) : 0<m ∧ m≤(word A W).length := by
  obtain ⟨n,l,rfl⟩ := p
  have := left_pos A W i
  rw [offset,pieces _ _ i,List.length_append,List.length_append]
  omega

theorem AtGap.lt (p : AtGap A W i m) (q : AtGap A W j n) (e : i<j) : n<m := by
  obtain ⟨a,d,rfl⟩ := p
  obtain ⟨b,h,rfl⟩ := q
  have := reverse_order A W e
  unfold offset;omega

theorem AtGap.le (p : AtGap A W i m) (q : AtGap A W j n) (e : m≤n) : j ≤ i :=
  le_of_not_gt (fun h => e.not_gt (p.lt q h))

theorem at_some {L : List (Fin g)} (p : 0<m) (h : m≤(L.flatMap (band A W)).length) :
    ∃ l i r n, L=l++i::r ∧ n≤(W i).length ∧
      m=(l.flatMap (band A W)).length+1+n := by
  induction L generalizing m with
  | nil => simp at h;omega
  | cons j L ih =>
    rw [List.flatMap_cons,List.length_append] at h
    by_cases e : m≤(band A W j).length
    · rw [band,List.length_cons] at e
      exact ⟨[],j,L,m-1,rfl,by omega,by simp;omega⟩
    obtain ⟨l,i,r,n,v,f,z⟩ := ih (m:=m-(band A W j).length) (by omega) (by omega)
    exact ⟨j::l,i,r,n,by rw [v];rfl,f,by rw [List.flatMap_cons,List.length_append];omega⟩

theorem locate (p : 0<m) (h : m≤(word A W).length) : ∃ i, AtGap A W i m := by
  obtain ⟨l,i,r,n,v,f,z⟩ := at_some (L:=order _) p h
  exact ⟨i,n,f,by rw [offset,left,(order_split v).1,List.length_append];exact z⟩

theorem map_put (x : α) (e : W i=u++v) :
    put (word A W) x (offset A W i u.length)=word A (Function.update W i (u++x::v)) := by
  have eq : word A W=(left A W i++u)++(v++right A W i) := by rw [pieces _ _ i,e];simp
  rw [replace,put,eq,show offset A W i u.length=(left A W i++u).length from List.length_append.symm,
    List.take_left,List.drop_left]
  simp

theorem AtGap.cut (p : AtGap A W i m) (x : α) :
    ∃ u v, W i=u++v ∧ m=offset A W i u.length ∧
      put (word A W) x m=word A (Function.update W i (u++x::v)) := by
  obtain ⟨n,l,rfl⟩ := p
  have t : (W i).take n++(W i).drop n=W i := List.take_append_drop _ _
  refine ⟨_,_,t.symm,by rw [List.length_take,Nat.min_eq_left l],?_⟩
  simpa only [List.length_take,Nat.min_eq_left l] using map_put (A:=A) x t.symm

theorem offset_constant (h : ∀ j, (W j).length=(Z j).length) :
    offset A W i n=offset A Z i n := by
  unfold offset left
  simp only [List.length_append,List.length_flatMap,band,List.length_cons,h]

end Barrier.Lift

