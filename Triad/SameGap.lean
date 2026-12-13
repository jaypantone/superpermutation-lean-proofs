import Triad.GapUtil

/-! In two different successful deletions in the same gap, the two
remaining stationary pairs must be active. Their common letter lies
between the deleted positions. -/
namespace Barrier.Gap
noncomputable section

variable {α ι : Type*}
theorem cut_odd (L : Labels α) {x y : α} {s m u a b : List α}
    (nodup : (a++(s++x::m++y::u)++b).Nodup)
    (eq : L.sign x (a++(s++m++y::u)++b)=L.sign y (a++(s++x::m++u)++b)) :
    m.length%2=1 ∧ y∉m := by
  have e : (a++s++x::m++y::(u++b)).Nodup := by simpa [List.append_assoc] using nodup
  have n := List.nodup_append.mp e
  have hy : y∉a++s++x::m := fun h => n.2.2 _ h _ List.mem_cons_self rfl
  have hx : x∉a++s :=
    fun h => (List.nodup_append.mp n.1).2.2 _ h _ List.mem_cons_self rfl
  refine ⟨L.separation (u:=u++b) hx hy ?_,fun h => hy (by simp [h])⟩
  simpa [List.append_assoc] using eq

theorem triple {x y : α} {s m u : List α} (odd : m.length%2=1)
    (len : (s++m++y::u).length=2) :
    ∃ b, s++x::m++y::u=[x,b,y] ∧ s++m++y::u=[b,y] ∧ s++x::m++u=[x,b] := by
  simp only [List.length_append,List.length_cons] at len
  have es := List.length_eq_zero_iff.mp (by omega : s.length=0)
  have eu := List.length_eq_zero_iff.mp (by omega : u.length=0)
  have em : m.length=1 := by omega
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp em
  subst s
  subst u
  exact ⟨b,rfl,rfl,rfl⟩

variable [Fintype ι] {Q : Rule α ι} {U V W : ι → List α} {i : ι} {x y : α}

def Ends (Q : Rule α ι) (W U V : ι → List α) (i : ι) (x y : α) :=
  Q.live U i=true ∧ Q.live V i=true ∧
  ∃ b, W i=[x,b,y] ∧ U i=[b,y] ∧ V i=[x,b]

omit [Fintype ι] in
theorem Ends.ne (a : Ends Q W U V i x y) (h : (W i).Nodup) : x≠y := by
  obtain ⟨_,_,_,e,_⟩ := a
  rw [e,List.nodup_cons] at h
  exact fun eq => h.1 (by simp [eq])

namespace Rule
theorem local_pair (a : Labels.Deletes W i x U) (b : Labels.Deletes W i y V)
    (different : x≠y) (nodup : (Q.order.flatMap W).Nodup)
    (eq : Q.value U x=Q.value V y) {s m u : List α}
    (ww : W i=s++x::m++y::u) (wu : U i=s++m++y::u) (wv : V i=s++x::m++u) :
    Ends Q W U V i x y := by
  have off : ∀ j, j ≠ i → U j=V j := fun j h => (a.off _ h).symm.trans (b.off _ h)
  have live : Q.live U=Q.live V := congrArg Q.select (equals off eq)
  obtain ⟨l,r,h,p,q⟩ := separate_list Q.once (Q.all i) a.off b.off
  rw [h,ww] at nodup
  have sg : Q.lab.sign x (Q.order.flatMap U)=Q.lab.sign y (Q.order.flatMap V) :=
    congrArg Value.parity eq
  rw [p,q,wu,wv] at sg
  obtain ⟨odd,missing⟩ := cut_odd Q.lab nodup sg
  cases yes : Q.live U i with
  | true =>
    obtain ⟨_,_,d,_⟩ := Q.active_pair yes
    have len : (U i).length=2 := by rw [d]; rfl
    rw [wu] at len
    refine ⟨yes,by rw [← live,yes],?_⟩
    rw [ww,wu,wv]
    exact triple odd len
  | false =>
    have res : Q.lab.check Q.digit U=Q.lab.check Q.digit V := congrArg Value.residue eq
    have h : (Q.lab.sum Q.digit W-Q.lab.sum Q.digit U)%Q.lab.modulus=
        (Q.lab.sum Q.digit W-Q.lab.sum Q.digit V)%Q.lab.modulus := by
      unfold Labels.check at res
      rw [Int.sub_emod,Int.sub_emod (Q.lab.sum Q.digit W) (Q.lab.sum Q.digit V),res]
    rw [Labels.sum_diff a.off,Labels.sum_diff b.off,ww,wu,wv] at h
    have e := Labels.exact_delta (L:=Q.lab) (d:=Q.digit i) (e:=Q.digit i)
      (s:=s) (u:=m++y::u) (t:=s++x::m) (w:=u) (x:=x) (y:=y)
      (by simpa only [Labels.delta,List.append_assoc,List.cons_append] using h)
    simp only [Labels.delta,List.append_assoc,List.cons_append] at e
    exfalso
    apply inactive (L:=Q.lab) (d:=Q.digit i) (s:=s) (u:=u) different missing odd
    · simp only [List.append_assoc,List.cons_append]
      omega
    · intro c
      have n := Q.inactive_sum off live yes count c (congrFun (congrArg Value.numbers eq) c)
      rwa [wu,wv] at n
    intro c
    have n := Q.inactive_sum off live yes positions c (congrFun (congrArg Value.weights eq) c)
    rwa [wu,wv] at n

end Rule
end
end Barrier.Gap

