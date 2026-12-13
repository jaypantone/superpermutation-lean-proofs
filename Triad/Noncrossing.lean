import Triad.Relays

/-! Reduce all repeated projected orders to a single hypothetical
rotation at an active pair, comparing only the sites of the two runs. -/
namespace Barrier.Lift
open Gap Circle
variable {β : ℕ → Type} {g : ℕ} {R : Relays β g}

theorem joined_simple {α : Type} {Z : Gaps α g} {L : List (Fin g)} (p : L.Nodup)
    (n : ∀ j, (Z j).Nodup) (dis : ∀ j k x, x∈Z j → x∈Z k → j=k) :
    (L.flatMap Z).Nodup := by
  induction L with
  | nil => exact .nil
  | cons j L ih =>
    obtain ⟨u,d⟩ := List.nodup_cons.mp p
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨n j,ih d,?_⟩
    rintro x a y b rfl
    obtain ⟨k,f,t⟩ := List.mem_flatMap.mp b
    exact u ((dis _ _ _ a t).symm ▸ f)

structure Separated (R : Relays β g) (Q : (i : ℕ) → Rule (β i) (Fin g)) : Prop where
  sites : ∀ i M U x a b c d, R.run i M U x a b → R.run i M U x c d → a=c ∧ b=d
  tests : ∀ i M U V x y a b c d, R.run i M U x a b → R.run i M V y c d →
    (Q i).value U x=(Q i).value V y
  crossing : ∀ i M U V x y a b c d k z, R.run i M U x a b → R.run i M V y c d →
    (Q i).live U k=true → (Q i).live V k=true →
    U k=[y,z] → V k=[z,x] → (∀ j, j≠k → U j=V j) →
    Visits a.val b.val ⟨k.val,2⟩ → Visits c.val d.val ⟨k.val,0⟩ → False

namespace Separated
variable {Q : (i : ℕ) → Rule (β i) (Fin g)}
variable (h : Separated R Q)
include h

theorem no_cross {i : ℕ} {M : Mask g} {U V Z : Gaps (β i) g} {x y : β i}
    {a b c d k : Fin g} {m n : ℕ}
    (r : R.run i M U x a b) (s : R.run i M V y c d)
    (p : Insertion U x Z k m) (q : Insertion V y Z k n)
    (t : Visits a.val b.val ⟨k.val,m⟩) (u : Visits c.val d.val ⟨k.val,n⟩)
    (ok : (Z k).Nodup) (f : Ends (Q i) Z V U k y x) : False := by
  obtain ⟨v,w,z,e,l,g⟩ := f
  obtain ⟨P,_,u₁,_,rfl⟩ := p.atSite
  obtain ⟨D,_,u₂,_,rfl⟩ := q.atSite
  rw [e] at ok
  have d₁ : P=[y,z] := (Gap.same_deletion (u₁.symm.trans
    (show Z k=[y,z]++x::[] from e)) (by rw [←u₁,e];exact ok)).1
  have d₂ : D=[] := (Gap.same_deletion (u₂.symm.trans
    (show Z k=[]++y::[z,x] from e)) (by rw [←u₂,e];exact ok)).1
  rw [d₁] at t
  rw [d₂] at u
  exact h.crossing _ _ _ _ _ _ _ _ _ _ _ _ r s w v g l
    (fun j ne => (p.off j ne).symm.trans (q.off j ne)) t u

theorem disjoint : DisjointRuns R := by
  intro i M U V x y a b c d Z k m l n r s p q t u ok uni
  obtain ⟨rfl,w⟩ := Rule.pair p.deletes q.deletes (joined_simple (Q i).once ok uni)
    (h.tests _ _ _ _ _ _ _ _ _ _ r s)
  rcases w with ⟨rfl,rfl⟩|w|w
  · exact ⟨rfl,rfl,h.sites _ _ _ _ _ _ _ _ r s⟩
  · exact (h.no_cross s r q p u t (ok _) w).elim
  exact (h.no_cross r s p q t u (ok _) w).elim

end Separated
end Barrier.Lift

