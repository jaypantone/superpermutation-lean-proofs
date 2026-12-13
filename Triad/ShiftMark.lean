import Triad.LapMark

/-! Changing checkpoints. The queue shifts by one entry, while the
old letters shift by the first adjusted spacing plus two. -/
namespace Barrier.Lap
open Hooks
variable {α : Type} {a : List α} {u v : Packet α} {M N : Mark α}

theorem packet_eq (h : shape u=shape v) (e : body u=body v) : u=v := by
  induction u generalizing v with
  | nil =>
    have l := congrArg List.length h
    rw [shape_length,shape_length] at l
    exact (List.length_eq_zero_iff.mp l.symm).symm
  | cons c u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      obtain ⟨p,x⟩ := c
      obtain ⟨q,y⟩ := b
      obtain ⟨z,l⟩ := List.cons.inj h
      obtain ⟨len,rfl⟩ := Prod.mk.inj z
      obtain ⟨rfl,w⟩ := List.append_inj e len
      rw [ih l w]

def Id.next (b : Id α) (d : ℕ) : Id α :=
  ⟨b.x,b.queue.rotate 1,b.letters.rotate (d+2)⟩

def spaced : Queue → Queue
  | [] => []
  | a::q => a::raise q

theorem restore (h : Sparse u) : raise (lower (shape u))=shape u := by
  unfold raise lower shape
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro c m
  simp [Nat.sub_add_cancel (h c m)]

namespace Mark

theorem realShape (h : Good a M) : spaced M.id.queue=shape M.pkt := by
  have := h.second
  simp only [id,spaced,pkt,shape_cons,raise_cons,restore h.sparse,
    Nat.sub_add_cancel (by omega : 2≤M.B.length)]

def moved (M : Mark α) :=
  (M.B.drop 2,M.z)::(M.rest++[(M.A++M.B.take 2,M.y)])

theorem movement (h : Good a M) :
    spaced (M.id.next M.A.length).queue=shape M.moved ∧
    (M.id.next M.A.length).letters=body M.moved := by
  have := h.second
  constructor
  · simp only [id,Id.next,moved,List.rotate_cons_succ,List.rotate_zero,List.cons_append,
      spaced,shape_cons,shape_sum]
    have e : raise (lower (shape M.rest)++[(M.A.length,M.y)])=
        shape M.rest++[(M.A.length+2,M.y)] := by
      rw [raise,List.map_append]
      exact congrArg (·++[(M.A.length+2,M.y)]) (restore h.sparse)
    rw [e]
    simp [shape,List.length_take,Nat.min_eq_left (by omega : 2≤M.B.length)]
  change (body M.pkt).rotate (M.A.length+2)=_
  have eq : body M.pkt=(M.A++M.B.take 2)++(M.B.drop 2++body M.rest) := by
    simp [pkt]
    rw [← List.append_assoc,List.take_append_drop]
  have l : M.A.length+2=(M.A++M.B.take 2).length := by simp;omega
  rw [eq,l,List.rotate_append_length_eq]
  simp [moved,body]

theorem next_packet (h : Good a M) (g : Good a N) (e : N.id=M.id.next M.A.length) :
    N.pkt=M.moved := by
  apply packet_eq
  · rw [← realShape g,e,(movement h).1]
  change N.id.letters=_
  rw [e,(movement h).2]

end Mark
end Barrier.Lap

