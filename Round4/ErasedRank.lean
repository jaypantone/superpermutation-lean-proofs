import Round4.EnvelopeFrame
import Round4.PhysicalRanks
import Quantitative.OldCirclePrefix

namespace Round4.RendererRanks
open Finset Round4.Catalogue CoefficientTwoPrecision
open StationaryCircle StationaryUpdate OldCirclePrefix
open SuperpermutationUpperBound.Transport
variable {α : Type} [DecidableEq α] {M d r h : Nat} [NeZero M]

/-- Number of kept letters strictly preceding the named occurrence. -/
def erasedRank (keep : α → Bool) (z : α) (l : List α) : Nat :=
  ((l.take (l.idxOf z)).filter keep).length

theorem rank_left (keep : α → Bool) (z : α) (a b : List α) (mem : z∈a) :
    erasedRank keep z (a++b)=erasedRank keep z a := by
  rw [erasedRank,List.idxOf_append_of_mem mem,List.take_append_of_le_length (List.idxOf_le_length ..)]
  rfl

theorem rank_right (keep : α → Bool) (z : α) (a b : List α) (mem : z∉a) :
    erasedRank keep z (a++b)=(a.filter keep).length+erasedRank keep z b := by
  rw [erasedRank,List.idxOf_append_of_notMem mem,List.take_add,List.take_append_length,List.drop_append_length,
    List.filter_append,List.length_append]
  rfl

omit [NeZero M] in
/-- Rotating the literal word shifts every erased rank by the same
amount modulo the length of the surviving background, including when
the tracked name itself is erased. -/
theorem erased_rotation (keep : α → Bool) {l v : List α} (nd : l.Nodup) (eq : l.IsRotated v)
    (len : (l.filter keep).length=M) :
    ∃ t : ZMod M, ∀ z∈l, (erasedRank keep z l:ZMod M)=erasedRank keep z v+t := by
  obtain ⟨n,rfl⟩ := eq
  let a := l.take (n%l.length); let b := l.drop (n%l.length)
  have split : a++b=l := List.take_append_drop .. 
  have rot : l.rotate n=b++a := List.rotate_eq_drop_append_take_mod
  refine ⟨(a.filter keep).length,fun z mem => ?_⟩
  have sources := (List.nodup_append.mp (split ▸ nd)).2.2
  have cycle : (((a.filter keep).length:Nat):ZMod M)+(b.filter keep).length=0 := by
    have h := congrArg (fun u : Nat => (u:ZMod M)) len
    rw [← split,List.filter_append,List.length_append,Nat.cast_add,ZMod.natCast_self] at h; exact h
  rw [rot,← split]
  by_cases inside : z∈a
  · rw [rank_left _ _ _ _ inside,rank_right _ _ _ _ (fun h => sources z inside z h rfl),Nat.cast_add]
    linear_combination -cycle
  · rw [rank_right _ _ _ _ inside,rank_left _ _ _ _ ((List.mem_append.mp (split ▸ mem)).resolve_left inside),Nat.cast_add,add_comm]

/-- Inserting the mobile has a single, explicitly bounded effect on each
static prefix. If the mobile is erased its contribution vanishes. -/
theorem erased_insertion (keep : α → Bool) (l : List α) (mobile z : α) (ne : mobile ≠ z) (g : Nat) :
    ∃ b : Bool, erasedRank keep z (insertLetter l mobile g)=erasedRank keep z l+
      (if b then (keep mobile).toNat else 0) := by
  let a := l.take g; let tail := l.drop g
  have split : a++tail=l := List.take_append_drop ..
  change ∃ b : Bool, erasedRank keep z ((a++[mobile])++tail)=_
  rw [List.append_assoc]
  by_cases before : z∈a
  · refine ⟨false,?_⟩; rw [rank_left _ _ _ _ before]
    have orig := rank_left keep z a tail before; rw [split] at orig; simp [orig]
  · have orig := rank_right keep z a tail before; rw [split] at orig
    refine ⟨true,?_⟩
    rw [orig,rank_right _ _ _ _ before,rank_right _ _ _ _ (by simpa using Ne.symm ne)]
    cases h : keep mobile <;> simp [h]; omega

namespace Frame
variable (F : Frame α d M)

/-- In its own anchored frame a resident has exactly its named background
rank after all active letters have been erased. -/
theorem native_erased_rank (raw : RawGeometry r h F.shape)
    (keep : α → Bool) (old : ∀ i, keep (F.bg i)=true) (active : ∀ j, keep (F.label j)=false)
    (i : Fin (d+2)) : erasedRank keep (F.res i) F.anchored=(F.cuts i).val := by
  have small : 0 < (block F.bg F.res F.cuts (F.cuts i)).length := by
    simp [target_block _ _ _ (F.cuts_injective raw) i]
  have get := GuardPositions.render_getElem_block F.bg F.res F.cuts (F.cuts i) 0 small
  have value : (block F.bg F.res F.cuts (F.cuts i))[0]'small=F.res i := by
    simp [target_block _ _ _ (F.cuts_injective raw) i]
  simp only [value,Nat.add_zero] at get
  let p := GuardCoordinates.blockStart F.bg F.res F.cuts (F.cuts i)
  have idx : F.stationary.idxOf (F.res i)=p := by
    change F.stationary[p]?=some (F.res i) at get
    have lt : p<F.stationary.length := by
      by_contra! inv; rw [List.getElem?_eq_none (by omega)] at get; contradiction
    rw [List.getElem?_eq_getElem lt] at get
    rw [← Option.some.inj get]; exact F.stationary_nodup.idxOf_getElem _ _
  have projected := OldCirclePrefix.prefix_filter F.bg F.res F.cuts keep old (fun j => active (some j))
    (F.cuts i) 0 small
  simp only [Nat.add_zero] at projected
  have base : erasedRank keep (F.res i) F.stationary=(F.cuts i).val := by
    rw [erasedRank,idx]; change (((render F.bg F.res F.cuts).take (GuardCoordinates.blockStart F.bg F.res F.cuts (F.cuts i))).filter keep).length=_
    rw [projected]; simp
  have ne : F.label none ≠ F.res i := fun eq => Option.some_ne_none i (F.label.injective eq.symm)
  obtain ⟨b,hb⟩ := erased_insertion keep F.stationary (F.label none) (F.res i) ne (F.gap%F.stationary.length)
  change erasedRank keep (F.res i) (insertLetter F.stationary (F.label none) (F.gap%F.stationary.length))=_
  simpa only [base,active,Bool.toNat_false,ite_self,Nat.add_zero] using hb

end Frame

/-- A joint row determines the foreign native stationary vector from one
literal current row by erasing the named foreign block. -/
theorem foreign_erased_ranks (F G : Frame α d M) (rg : RawGeometry r h G.shape)
    (keep : α → Bool) (old : ∀ i, keep (G.bg i)=true) (active : ∀ j, keep (G.label j)=false)
    (meet : F.literal.IsRotated G.literal) :
    ∃ t : ZMod M, ∀ i, (erasedRank keep (G.res i) F.anchored:ZMod M)=
      (G.shape i).val+t+(G.phase i).toNat := by
  have rot := G.anchored_rotates.trans (meet.symm.trans F.anchored_rotates.symm)
  have size : (G.anchored.filter keep).length=M := by
    have perm := (insertLetter_perm G.stationary (G.label none) (G.gap%G.stationary.length)).filter keep
    have e := perm.length_eq
    simp only [List.filter_cons,active,Bool.false_eq_true,ite_false] at e
    change (G.anchored.filter keep).length=(G.stationary.filter keep).length at e
    rw [e]; change ((render G.bg G.res G.cuts).filter keep).length=M
    rw [delete_residents G.bg G.res G.cuts keep old (fun j => active (some j))]
    simp
  obtain ⟨shift,same⟩ := erased_rotation keep G.anchored_nodup rot size
  refine ⟨G.shift-shift,fun i => ?_⟩
  have inRow : G.res i ∈ G.anchored := G.anchored_mem ((mem_block ..).mpr (Or.inl ⟨i,rfl,rfl⟩))
  have eq := same (G.res i) inRow
  rw [G.native_erased_rank rg keep old active i,G.cuts_value] at eq
  linear_combination -eq

end Round4.RendererRanks
