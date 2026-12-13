import Triad.Roster

/-! Consecutive lifted sweeps have the same track and mask.
A cycle must contain a positive multiple of the clock period. -/
namespace Barrier.Lift
noncomputable section
open Paths Catalogue
open scoped Classical
variable {α : Type} {β : ℕ→Type} {a : List α} {o : α} {g i j : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q D : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {J H : Course (Point α g) g}

namespace Roster
variable {L K : List (Edge α g)} {E : Edge α g}

def time (F : Fleet α β) (B : Catalogue β g) (i : ℕ) (M : Mask g) (P : Point α g) :=
  B.clock i M (P.scan F i)

variable (h : Roster F R a o B L)
include h

theorem tick (e : E∈L) (v : E.s.Live F R a o i M) :
    a.length^6≤B.period i ∧ 0<B.period i ∧ time F B i M E.s<B.period i ∧
    time F B i M E.t=(time F B i M E.s+1)%B.period i ∧ E.t.Live F R a o i M := by
  have k := h.get e
  obtain ⟨rfl,rfl⟩ := v.unique k.full.start
  obtain ⟨l,p,q,s⟩ := h.regular.cycle _ _ _ k.matchPath
  exact ⟨l,p,q,s,k.full.stop⟩

theorem total (p : Follows Edge.s Edge.t P K Q) (m : ∀ E∈K, E∈L)
    (v : P.Live F R a o i M) (b : time F B i M P<B.period i) :
    time F B i M Q=(time F B i M P+K.length)%B.period i := by
  induction p with
  | stay => rw [List.length_nil,Nat.add_zero,Nat.mod_eq_of_lt b]
  | step E _ ih =>
    obtain ⟨_,l,_,e,u⟩ := h.tick (m _ List.mem_cons_self) v
    rw [ih (fun _ r => m _ (List.mem_cons_of_mem _ r)) u (by rw [e];exact Nat.mod_lt _ l),
      e,Nat.mod_add_mod,List.length_cons,add_assoc,add_comm 1]

theorem period : Long Edge.s Edge.t (a.length^6) L := by
  intro P K ne m f
  obtain ⟨E,e,rfl⟩ := f.first ne
  have v := (h.get (m _ e)).full.start
  obtain ⟨q,_,t,_⟩ := h.tick (m _ e) v
  have z := h.total f m v t
  have pos := List.length_pos_iff.mpr ne
  apply q.trans
  by_contra! short
  by_cases l : time F B E.track E.mask E.s+K.length<B.period E.track
  · rw [Nat.mod_eq_of_lt l] at z; omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt l),Nat.mod_eq_of_lt (by omega)] at z
  omega

end Roster
end
end Barrier.Lift

