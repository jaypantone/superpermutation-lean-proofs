import Triad.LapPlan
import Mathlib.Data.Finset.Card

/-! Use the first as-yet-unprocessed label to identify the segment,
and the designated last resident to identify its lap. -/
namespace Barrier.Lap
open Hooks
variable {α : Type} {a : List α} {m p l : ℕ} {q r u v : Queue} {x y : U} {M N : Mark α}

theorem sixteen : Fintype.card U=16 := by simp [U,F]

theorem complete_unique (t : List U) (len : t.length=16) (covers : ∀ i, i∈t) : t.Nodup := by
  have eq : t.toFinset=Finset.univ :=
    Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (covers i))
  rw [List.nodup_iff_length_dedup_eq,← List.card_toFinset,eq,Finset.card_univ,sixteen,len]

theorem Plan.nodup (h : Plan m x p q) : (people q).Nodup :=
  (List.nodup_cons.mp (complete_unique (x::people q) (by simp [h.size])
    (fun i => List.mem_cons.mpr (h.full i)))).2

theorem Plan.simple (h : Plan m x p q) : q.Nodup := List.Nodup.of_map _ h.nodup

theorem At.next (h : At M a x p ((m,y)::q)) (g : At N a x (p+m+2) (q++[(m,y)])) :
    N.id=M.id.next M.A.length := by
  have u : (M.A.length,M.y)=(m,y) := (List.cons.inj (congrArg Id.queue h.2)).1
  rw [h.2,g.2,(Prod.mk.inj u).1]
  simp [key,Id.next,List.rotate_cons_succ,List.rotate_rotate,Nat.add_assoc]

theorem At.unique (h : At M a x p q) (g : At N a x p q) : M.start=N.start := by
  have eq := h.2.trans g.2.symm
  have u : M.x=N.x := congrArg Id.x eq
  have shape : shape M.pkt=shape N.pkt := by
    rw [← Mark.realShape h.1,← Mark.realShape g.1,eq]
  have d := packet_eq shape (congrArg Id.letters eq)
  simp only [Mark.pkt,List.cons.injEq,Prod.mk.injEq] at d
  simp only [Mark.start,Mark.regular,u,d.1.1,d.1.2,d.2.1.1,d.2.1.2,d.2.2]

def Offset (a : List α) (x : U) (p : ℕ) (u v : Queue) (M : Mark α) :=
  ∃ b c, u=b++c ∧ c≠[] ∧ At M a x (p+wt 2 b) (c++v++b)

theorem Offset.mentions (o : Offset a x p u v M) : M.y ∈ people u := by
  obtain ⟨b,c,rfl,ne,_,e⟩ := o
  cases c with
  | nil => contradiction
  | cons z c =>
    have t := (Prod.mk.inj (List.cons.inj (congrArg Id.queue e)).1).2
    rw [people_sum,t]
    exact List.mem_append_right _ (List.mem_cons_self)

theorem Offset.extend (o : Offset a x (p+m+2) u (v++[(m,y)]) M) :
    Offset a x p ((m,y)::u) v M := by
  obtain ⟨b,c,rfl,ne,t⟩ := o
  refine ⟨(m,y)::b,c,rfl,ne,?_⟩
  rw [show p+wt 2 ((m,y)::b)=p+m+2+wt 2 b by simp [wt,Nat.mul_succ];omega]
  simpa [List.append_assoc] using t

theorem Offset.first (h : At M a x p ((m,y)::(u++v))) :
    Offset a x p ((m,y)::u) v M := by
  refine ⟨[],(m,y)::u,rfl,by simp,?_⟩
  simpa [wt,draw] using h

end Barrier.Lap

