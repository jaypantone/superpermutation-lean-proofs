import Triad.RootBudget

/-! Insert the mobile immediately after the distinguished anchor.
This is injective simultaneously over all tracks, and only one
raw gap changes. Thus a single full-order exception suffices. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Assemble
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m r c : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {L : List (Edge α g)} {E : Edge α g}

def Fault (F : Fleet α β) (a : List α) (o : α) (B : Catalogue β g) (D : List α) :=
  ∃ i<F.count, ∃ P∈failed F a o B i, expand P 0=D

theorem at_zero (p : P.Sound F a o i) (q : Q.Sound F a o j)
    (eq : expand P 0=expand Q 0) : i=j ∧ P=Q := by
  obtain ⟨u,r⟩ := p.root
  obtain ⟨v,t⟩ := q.root
  rw [expand,expand,r,t] at eq
  change o::P.x::u=o::Q.x::v at eq
  obtain ⟨e,rfl⟩ := List.cons.inj (List.cons.inj eq).2
  have f : i=j := by
    by_contra ne
    have z := F.single _ _ ne P.x p.mobile
    rw [e,q.mobile] at z;contradiction
  exact ⟨f,p.unique q (by rw [Point.body,Point.body,e,t,r])⟩

theorem fault_bound (e : o∈a) (F : Fleet α β) (B : Catalogue β g) :
    totalFaults F a o B≤((orders a o).filter (Fault F a o B)).card := by
  unfold totalFaults
  rw [← card_sigma (σ:=fun _ => Point α g)]
  refine card_le_card_of_injOn (fun z => expand z.2 0) ?_ ?_
  · rintro ⟨i,P⟩ m
    obtain ⟨k,q⟩ := mem_sigma.mp m
    have s := mem_station.mp (mem_filter.mp q).1
    refine mem_filter.mpr ⟨?_,i,mem_range.mp k,P,q,rfl⟩
    obtain ⟨v,r⟩ := s.root
    have p : 0<a.length-1 := by
      rw [← Point.card_line s.perm,r];simp
    exact s.ordered e (s.inside p)
  rintro ⟨i,P⟩ m ⟨j,Q⟩ t z
  have p := mem_station.mp (mem_filter.mp (mem_sigma.mp m).2).1
  have q := mem_station.mp (mem_filter.mp (mem_sigma.mp t).2).1
  obtain ⟨r,s⟩ := at_zero p q z
  change i=j at r
  change P=Q at s
  rw [r,s]

theorem Fault.single (e : Fault F a o B D) :
    ∃ i<F.count, ∃ P : Point α g, P.Sound F a o i ∧ Stalled F B i P ∧
      ∃ j, ∃ Z : Gaps α g, D=word P.A Z ∧ Clean F.anchor P.A Z ∧
        (∀ l, l≠j → Z l=P.W l) ∧ (∀ k, k≠i → F.data Z k=F.data P.W k) := by
  obtain ⟨i,l,P,m,rfl⟩ := e
  obtain ⟨q,r⟩ := mem_filter.mp m
  have s := mem_station.mp q
  have len : 1≤P.line.length := by obtain ⟨_,w⟩ := s.root;rw [w];simp
  obtain ⟨j,t⟩ := locate (A:=P.A) (W:=P.W) (m:=1) (by decide) len
  obtain ⟨u,v,d,_,w⟩ := t.cut P.x
  exact ⟨i,l,P,s,r,j,_,w,s.clean.insert (F.away _ _ s.mobile) d,
    fun _ f => Function.update_of_ne f _ _,F.others (fun _ f => other_edit d (f _ s.mobile))⟩

end
end Barrier.Lift

