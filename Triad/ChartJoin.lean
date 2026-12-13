import Triad.Rechart

/-! Pending full charts cost less than two circumferences of extra
spelling per old order. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound SuperpermutationUpperBound.Partition
variable {α : Type} {d x y p : List α} {s z u : α} {h : ℕ}

theorem overlap (xend : p.IsSuffix x) (ystart : p.IsPrefix y) (e : p.length=h) :
    OverlapCompatible h x y := by
  subst h
  exact ⟨xend.length_le,ystart.length_le,
    (List.suffix_iff_eq_drop.mp xend).symm.trans (List.prefix_iff_eq_take.mp ystart)⟩

theorem consecutive (n : ℕ) (l : d.length=h) (pos : 1 ≤ h)
    (xend : (rot d n).IsSuffix x) (ystart : (rot d (n+1)).IsPrefix y) :
    OverlapCompatible (h-1) x y := by
  have eq : (rot d (n+1)).take (h-1)=(rot d n).drop 1 := by
    rw [rot_add_one]
    simpa only [rot_length,l] using (take_rot_eq_drop (rot d n) 1 (by simp [l,pos]))
  apply overlap (((rot d n).drop_suffix 1).trans xend) _ (by simp [l])
  rw [← eq]
  exact (List.take_prefix _ _).trans ystart

def chartPart (d : List α) (u s z : α) (n : ℕ) :=
  Completion.packingRows ((List.range n).map (fullChartAt d u s)) z

theorem nextPart (d : List α) (u s z : α) (n : ℕ) :
    chartPart d u s z (n+1)=chartPart d u s z n ++
      Completion.completeRows (fullChartAt d u s n) z := by
  simp [chartPart,Completion.packingRows,List.range_succ]

theorem concatenate (l : d.length=h) (pos : 1≤h)
    (ok : ∀ n, ∃ w, Shows (Completion.completeRows (fullChartAt d u s n) z) w ∧
      w.length=Cost.price h+h ∧ (rot d n).IsPrefix w ∧ (rot d n).IsSuffix w)
    (n : ℕ) :
    ∃ w, Shows (chartPart d u s z (n+1)) w ∧
      w.length=(n+1)*Cost.price h+h+n ∧ (rot d n).IsSuffix w := by
  induction n with
  | zero =>
    obtain ⟨w,q,len,_,v⟩ := ok 0
    refine ⟨w,?_,by simp [len],v⟩
    simpa [nextPart,chartPart,Completion.packingRows] using q
  | succ n ih =>
    obtain ⟨x,a,c,e⟩ := ih
    obtain ⟨y,b,g,f,v⟩ := ok (n+1)
    have j := consecutive _ l pos e f
    have sy := suffix_overlapJoin j.2.2
    rw [nextPart]
    refine ⟨_,a.combine b (prefix_overlapJoin _ _ _).isInfix sy.isInfix,?_,v.trans sy⟩
    have := length_overlapJoin_add (u:=x) j.2.1
    rw [Nat.succ_mul (n+1)]
    omega

theorem charts (l : d.length=h) (pos : 1≤h)
    (hd : d.Nodup) (hu : u∉d) (hs : s∉d) (su : s≠u)
    (hz : z∉d) (zu : z≠u) (zs : z≠s) :
    Spells (Completion.packingRows (fullChart d u s) z) (Cost.price h*h+2*h) := by
  have ok (n : ℕ) : ∃ w, Shows (Completion.completeRows (fullChartAt d u s n) z) w ∧
      w.length=Cost.price h+h ∧ (rot d n).IsPrefix w ∧ (rot d n).IsSuffix w := by
    have miss : z ∉ (fullChartAt d u s n).base := by
      have e : z∉rot d n := fun m => hz ((rot_perm d n).mem_iff.mp m)
      simp [fullChartAt,e,zu]
    have w := chart_word (fullChartAt_valid hd hu hs su n)
      (fullChartAt_length d u s n).symm miss zs (by simp [l]) pos
    have eq : (fullChartAt d u s n).base.take h=rot d n := by
      change (rot d n++[u]).take h=_
      rw [show h=(rot d n).length by simp [l],List.take_append_length]
    rwa [eq] at w
  obtain ⟨w,q,b,_⟩ := concatenate l pos ok (h-1)
  rw [Nat.sub_add_cancel pos] at q b
  rw [← l] at q
  exact ⟨w,q,by rw [b,Nat.mul_comm (Cost.price h)];omega⟩

end Barrier.Assemble

