import Triad.Station

/-! Lift a successful track deletion to the actual interleaving.
Every winning circular order comes from an admitted point. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Gap Finset
variable {α : Type} {β : ℕ → Type} {a : List α} {o x : α} {G : α→Bool} {g i : ℕ}
  {F : Fleet α β} {R : Relays β g} {A : Plan α g} {W Z : Gaps α g}
  {j : Fin g} {u v : List α} {M : Mask g}

theorem Clean.remove (h : Clean G A Z) (b : Z j=u++x::v) :
    Clean G A (Function.update Z j (u++v)) := by
  refine ⟨h.1,fun k y e => ?_⟩
  by_cases f : k=j
  · subst k
    rw [Function.update_self,List.mem_append] at e
    exact h.2 j y (by rw [b];simp;tauto)
  rw [Function.update_of_ne f] at e
  exact h.2 _ _ e

theorem Fleet.removed {U : Gaps (β i) g} {y : β i} (d : Labels.Deletes (F.data Z i) j y U) :
    ∃ x u v, Z j=u++x::v ∧ F.belongs i x=true ∧ F.name i x=y ∧
      F.data (Function.update Z j (u++v)) i=U := by
  obtain ⟨l,r,h,b⟩ := d.site
  obtain ⟨s,t,e,p,q⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x,f,rfl,w,k⟩ := List.map_eq_cons_iff.mp q
  obtain ⟨c,f',a,m,g⟩ := List.filter_eq_append_iff.mp e
  obtain ⟨D,v,rfl,n,h',z⟩ := split_filter g
  refine ⟨x,c++D,v,by rw [a,List.append_assoc],h',w,?_⟩
  funext l'
  by_cases same : l'=j
  · subst l'
    simp [data,project,m,n,p,z,k,b]
  rw [←d.off _ same]
  simp only [data,project,Function.update_of_ne same]

theorem winner_point (n : a.Nodup) (p : (word A Z).Perm a) (b : Clean F.anchor A Z)
    (r : rooted o (word A Z)) (w : R.lead F.count (F.data Z)=some i) :
    ∃ P : Point α g, P.Admitted F R a o i (R.mask F.count i (F.data Z)) ∧
      word A Z∈P.rows a.length := by
  obtain ⟨l,U,y,j,d,q⟩ := Contest.claim_of_lead w
  obtain ⟨x,u,v,c,k,h,z⟩ := Fleet.removed d
  let W := Function.update Z j (u++v)
  have f : W j=u++v := Function.update_self _ _ _
  have t : Function.update W j (u++x::v)=Z := by simp [W,← c]
  have perm : (x::word A W).Perm a := by
    apply (put_perm _ _ (offset A W j u.length)).symm.trans
    rw [map_put x f,t]; exact p
  refine ⟨⟨A,W,x⟩,⟨⟨b.remove c,r.all W,perm,k⟩,⟨l,_,w,rfl,?_,?_⟩,?_⟩,?_⟩
  · exact F.others (Z:=Z) (W:=W) (i:=i) (fun J h => by
      have v := other_edit f (h _ k)
      rwa [t] at v)
  · change _=population (F.data W i)
    rw [show F.data W i=U from z]
    exact Test.counts d (R.valid _ _ _ _ q) (F.unique (p.nodup_iff.mpr n) _)
  · change R.select _ _ (F.data W i) (F.name i x)
    rwa [show F.data W i=U from z,h]
  have m := Point.at_gap f perm
  rwa [t] at m

end
end Barrier.Lift

