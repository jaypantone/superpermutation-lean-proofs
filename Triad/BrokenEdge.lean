import Triad.CostsUnion

/-! The probability bound for one edge of the actual layout,
including all its boxes, all sections and all possible tags. -/
namespace Barrier.Lift.Growth
noncomputable section
open Finset Timeline Timeline.Job Circle Triad Tail Wiring _root_.Barrier.Lift.Layout
open scoped Classical
set_option synthInstance.maxSize 4096
open Sampling
variable {S H n j i k l h g t B D L : ℕ} {b d m : Width} {K : Arity} {c : Config}
  {a : Branch} {z : Box} {u : Display} {r : Rates}
namespace Ticketed
variable {F : Ticketed S g n i t} {μ : Lottery (Sampling.Field g F.s)}

abbrev menu (F : Ticketed S g n i t) := sections F.K F.c (digits S F.B F.H) (upper S)
abbrev faults (F : Ticketed S g n i t) (h : ℕ) := broken F.rooms.P (upper S) h

theorem card_places (q : z.height≤F.H) :
    (places F.rooms.P z).card=depths S z.height-depths S (z.height-1) :=
  depth_count (depths_mono S q)

variable (tune : Accuracy S L t D) (fine : 10000000000000000≤D)
    (share : Proportions r L i) (e : IID (r.cell F.s (k+3)) μ)
include tune fine share e

theorem few (p : z∈boxes F.K F.H (upper S)) (q : u∈F.menu z) (x : Tag F.s) :
    μ.prob (scarce F.rooms.P z u x)≤1/3^(100000050000*depths S z.height) := by
  obtain ⟨l,v,_⟩ := boxes_iff.mp p
  refine e.nine (places F.rooms.P z) (point F.rooms.P z u x)
    (fun _ _ => struck_depends _ _ _ _ _) (depth_apart _ _ _ _) (D:=D) ?_ ?_
  · intro j m
    have b : Layout.band (depths S) z j.val := (mem_filter.mp m).2
    exact tune.failure share e (initial l) (l:=Triad.key x j) b.2
      (fun k => F.rooms.raw (l:=(Triad.key x j,k)) p q b) (x j)
  rw [card_places v]
  exact digits_nine fine (depth_growth tune.start l).1 (depth_growth tune.start l).2

theorem one_box (p : z∈boxes F.K F.H (upper S)) :
    μ.prob (weak F.rooms.P z)≤1/3^(100000010000*depths S z.height) := by
  obtain ⟨l,v,_⟩ := boxes_iff.mp p
  refine weak_prob rfl (F.menu z) (fun _ => (section_iff F.rooms.dims).symm) ?_
    (fun _ q x => few tune fine share e p q x)
  have y := section_bound (z:=z) F.rooms.dims v
  rwa [upper_at S l] at y

theorem one_edge (p : 1≤h) (q : h≤F.H) (v : a∈edges F.K F.H h) :
    μ.prob (F.faults h a)≤1/3^(100000000000*depths S h) := by
  refine digit_union μ (localBoxes (upper S) h a) (weak F.rooms.P)
    (local_card _ _ _ (upper_big tune.start h)) (n:=100000010000*depths S h) ?_ ?_
  · rw [upper_at S p]; omega
  intro w m
  have b : w∈boxes F.K F.H (upper S) :=
    mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨p,q⟩,mem_biUnion.mpr ⟨_,v,m⟩⟩
  have y := one_box tune fine share e b
  rwa [(local_iff.mp m).1] at y

end Ticketed
end
end Barrier.Lift.Growth

