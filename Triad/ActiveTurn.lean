import Triad.StartPrice
import Triad.PairInvariant

/-! All eight bits and the residue are constant along any trace
of rotations at sites active on both sides. -/
namespace Barrier.Lift
noncomputable section
open Gap Circle
open scoped Classical
variable {α : Type} {g k : ℕ} {Q : Rule α (Fin g)} {u v : Local α g} {a b j : Fin g}
  {C H : Course (Local α g) g} {L : Trace (Local α g) g} {M : Mask g}

def Local.list (Q : Rule α (Fin g)) (u : Local α g) := u.x::Q.order.flatMap u.W
def Local.simple (Q : Rule α (Fin g)) (u : Local α g) := (u.list Q).Nodup
def Local.check (Q : Rule α (Fin g)) (u : Local α g) := Q.value u.W u.x

structure Act (Q : Rule α (Fin g)) (u : Local α g) (j : Fin g) (v : Local α g) : Prop where
  rot : Rot u j v
  pre : Q.live u.W j=true
  post : Q.live v.W j=true

theorem Act.triple (h : Act Q u j v) :
    ∃ W, Labels.Deletes W j u.x u.W ∧ Labels.Deletes W j v.x v.W ∧
      Ends Q W v.W u.W j v.x u.x := by
  obtain ⟨t,l,r,w⟩ := h.rot
  let Z := Function.update u.W j [v.x,t,u.x]
  have e : Z j=[v.x,t,u.x] := Function.update_self _ _ _
  exact ⟨Z,⟨⟨[v.x,t],[],e,l⟩,fun _ f => Function.update_of_ne f _ _⟩,
    ⟨⟨[],[t,u.x],e,r⟩,fun k f => (Function.update_of_ne f _ _).trans (w k f).symm⟩,
    h.post,h.pre,t,e,r,l⟩

theorem local_deletion {W : Gaps α g} (p : Labels.Deletes W j u.x u.W) :
    (Q.order.flatMap W).Perm (u.list Q) := by
  obtain ⟨s,t,z,h,_⟩ := separate_list Q.once (Q.all j) p.off p.off
  obtain ⟨b,c,e,l⟩ := p.site
  rw [Local.list,z,h,e,l]
  simpa using (List.perm_middle (l₁:=s++b) (l₂:=c++t) (a:=u.x))

theorem Act.perm (h : Act Q u j v) : (u.list Q).Perm (v.list Q) := by
  obtain ⟨_,p,q,_⟩ := h.triple
  exact (local_deletion p).symm.trans (local_deletion q)

theorem Act.check (h : Act Q u j v) (n : u.simple Q) : u.check Q=v.check Q := by
  obtain ⟨_,p,q,r⟩ := h.triple
  exact (Rule.invariant q p ((local_deletion p).nodup_iff.mpr n) r).symm

structure Active (Q : Rule α (Fin g)) (M : Mask g) (C : Course (Local α g) g) : Prop where
  follows : Trail C.s C.path C.t
  simple : C.s.simple Q
  steps : ∀ d∈C.path, Act Q d.s d.k d.t ∧ M d.k=0

theorem Active.constant (h : Active Q M C) (p : C.cut v) :
    (C.s.list Q).Perm (v.list Q) ∧ C.s.check Q=v.check Q := by
  have aux {s X t} (w : Trail s X t) (n : s.simple Q)
      (u : ∀ d∈X, Act Q d.s d.k d.t ∧ M d.k=0) (m : v=t ∨ v∈X.map Dart.s) :
      (s.list Q).Perm (v.list Q) ∧ s.check Q=v.check Q := by
    induction w with
    | stay =>
      simp only [List.map_nil,List.not_mem_nil,or_false] at m
      rw [m];exact ⟨.refl _,rfl⟩
    | step d _ ih =>
      obtain ⟨⟨r,_⟩,l⟩ := List.forall_mem_cons.mp u
      by_cases z : v=d.s
      · rw [z];exact ⟨.refl _,rfl⟩
      obtain ⟨p,q⟩ := ih (r.perm.nodup_iff.mp n) l
        (m.imp_right fun e => (List.mem_cons.mp e).resolve_left z)
      exact ⟨r.perm.trans p,(r.check n).trans q⟩
  exact aux h.follows h.simple h.steps p

end
end Barrier.Lift

