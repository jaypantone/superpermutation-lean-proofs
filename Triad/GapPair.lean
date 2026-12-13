import Triad.SameGap

/-! Global two-deletion lemma. Deletions include their witnesses as
splittings of a physical gap, with no alignment supplied. -/
namespace Barrier.Gap
noncomputable section
variable {α ι : Type*} {W U V : ι → List α} {i j : ι} {x y : α}

theorem gap_unique {ord : List ι} (one : (ord.flatMap W).Nodup)
    (a : i∈ord) (b : j∈ord) (p : x∈W i) (q : x∈W j) : i=j := by
  induction ord with
  | nil => contradiction
  | cons k ord ih =>
    rw [List.flatMap_cons,List.nodup_append] at one
    rcases List.mem_cons.mp a with e|e <;> rcases List.mem_cons.mp b with l|l
    · exact e.trans l.symm
    · subst k
      exact ((one.2.2 _ p _ (List.mem_flatMap.mpr ⟨_,l,q⟩)) rfl).elim
    · subst k
      exact ((one.2.2 _ q _ (List.mem_flatMap.mpr ⟨_,e,p⟩)) rfl).elim
    exact ih one.2.1 e l

theorem same_deletion {s t k u : List α}
    (e : s++x::k=t++x::u) (h : (s++x::k).Nodup) : s=t ∧ k=u := by
  have h' := e ▸ h
  rcases List.append_eq_append_iff.mp e with ⟨m,l,v⟩|⟨m,l,v⟩
  · cases m with
    | nil => simp_all
    | cons a m =>
      obtain ⟨r,z⟩ := List.cons.inj v
      exact ((List.nodup_cons.mp h.of_append_right).1 (by rw [z]; simp)).elim
  cases m with
  | nil => simp_all
  | cons a m =>
    obtain ⟨r,z⟩ := List.cons.inj v
    exact ((List.nodup_cons.mp h'.of_append_right).1 (by rw [z]; simp)).elim

def Straddle (W U V : ι → List α) (i : ι) (x y : α) :=
  ∃ s m u, W i=s++x::m++y::u ∧ U i=s++m++y::u ∧ V i=s++x::m++u

theorem straddles (a : Labels.Deletes W i x U) (b : Labels.Deletes W i y V) (ne : x≠y) :
    Straddle W U V i x y ∨ Straddle W V U i y x := by
  obtain ⟨s,k,e,h⟩ := a.site
  obtain ⟨t,u,g,l⟩ := b.site
  rcases List.append_eq_append_iff.mp (e.symm.trans g) with ⟨m,f,d⟩|⟨m,f,d⟩
  · cases m with
    | nil => exact (ne (List.cons.inj d).1).elim
    | cons c m =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj d
      left
      exact ⟨s,m,u,by rw [g,f],by rw [h,List.append_assoc]; rfl,by rw [l,f]⟩
  cases m with
  | nil => exact (ne (List.cons.inj d).1.symm).elim
  | cons c m =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj d
    right
    exact ⟨t,m,k,by rw [e,f],by rw [l,List.append_assoc]; rfl,by rw [h,f]⟩

variable [Fintype ι] {Q : Rule α ι}

theorem Rule.pair (a : Labels.Deletes W i x U) (b : Labels.Deletes W j y V)
    (nodup : (Q.order.flatMap W).Nodup) (eq : Q.value U x=Q.value V y) :
    i=j ∧ ((x=y ∧ U=V) ∨ Ends Q W U V i x y ∨ Ends Q W V U i y x) := by
  have ij := Labels.gap (L:=Q.lab) (D:=Q.digit) a b
    (fun i j _ => gap_unique nodup (Q.all i) (Q.all j)) (congrArg Value.residue eq)
  subst j
  refine ⟨rfl,?_⟩
  by_cases ne : x=y
  · subst y
    left
    refine ⟨rfl,?_⟩
    funext j
    by_cases h : j=i
    · subst j
      obtain ⟨s,k,e,u⟩ := a.site
      obtain ⟨t,w,d,v⟩ := b.site
      obtain ⟨l,r,z,_⟩ := separate_list Q.once (Q.all i) a.off b.off
      rw [z] at nodup
      have wi := nodup.of_append_left.of_append_right
      rw [e] at wi
      obtain ⟨p,q⟩ := same_deletion (e.symm.trans d) wi
      rw [u,v,p,q]
    exact (a.off _ h).symm.trans (b.off _ h)
  right
  rcases straddles a b ne with ⟨_,_,_,p,q,r⟩|⟨_,_,_,p,q,r⟩
  · exact Or.inl (Rule.local_pair a b ne nodup eq p q r)
  exact Or.inr (Rule.local_pair b a (Ne.symm ne) nodup eq.symm p q r)

end
end Barrier.Gap

