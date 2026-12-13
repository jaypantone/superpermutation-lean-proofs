import SuperpermutationUpperBound.Transport.Winding
import SuperpermutationUpperBound.Completion.PartitionCoverage
import SuperpermutationUpperBound.Completion.Paths
import SuperpermutationUpperBound.Partition.FullCharts

/-! Count the completion components directly. The local rows, paths,
orbit partition and spelling are the supplied SuperpermutationUpperBound
library. The construction follows its transport proof with completion
paths, including the two repairs. -/
namespace Barrier.Assemble
open SuperpermutationUpperBound
variable {α : Type}

abbrev Rows (α : Type) := List (Row α)

def Normal (m : ℕ) (rs : Rows α) := ∀ r ∈ rs, r.base.length=m ∧
  (r.visible=r.base.length ∨ r.visible=r.base.length-2)

def Closed (rs : Rows α) (j : ℕ) :=
  ∃ ts : List (Rows α), (∀ t ∈ ts, ClosedTrail t) ∧ ts.flatten.Perm rs ∧ ts.length ≤ j

variable {rs : Rows α} {m j : ℕ} {a : List α} {s : α}

theorem normal (h : BasedOn a s rs) : Normal a.length rs :=
  fun _ e => ⟨(h _ e).2.1.length_eq,(h _ e).2.2.2⟩

open Transport

theorem completed_inventory (rs : Rows α) (z : α) (h : ℕ) (n : 3 ≤ h+2)
    (ok : Normal (h+2) rs) :
    (((List.finRange rs.length).product (List.finRange (h+1))).flatMap
      (fun ip => Completion.portPath rs[ip.1.val] z ip.2.val)).Perm (Completion.packingRows rs z) := by
  simp only [List.product,List.flatMap_assoc,List.flatMap_map]
  have eq := congrArg (fun xs => xs.flatMap (fun r => Completion.completeRows r z))
    (finRange_map_getElem rs)
  rw [List.flatMap_map] at eq
  refine List.Perm.trans ?_ (List.Perm.of_eq eq)
  apply flatMap_perm_of_pointwise
  intro i _
  obtain ⟨len,kind⟩ := ok _ (List.getElem_mem i.isLt)
  have hport := Completion.portPaths_flatten_perm z (by rw [len];omega) kind
  rw [len,show h+2-1=h+1 by omega,← map_val_finRange,List.map_map] at hport
  exact hport

theorem complete_one (z : α) (h : ℕ) (n : 3 ≤ h+2)
    (c : ClosedTrail rs) (ok : Normal (h+2) rs) :
    Closed (Completion.packingRows rs z) (h+1) := by
  have p := List.length_pos_iff.mpr c.1
  let σ := rowPortSuccessor p (h+2) n (fun i => rs[i.val])
  let path (ip : Fin rs.length × Fin (h+1)) := Completion.portPath rs[ip.1.val] z ip.2.val
  have size (i : Fin rs.length) : rs[i.val].base.length=h+2 :=
    (ok _ (List.getElem_mem i.isLt)).1
  have shape (i : Fin rs.length) := (ok _ (List.getElem_mem i.isLt)).2
  have ne : ∀ ip, path ip ≠ [] := fun ip => Completion.portPath_nonempty _ _ _
  have inside (ip) : RowTrailCompatible ((path ip).head (ne ip)) (path ip).tail :=
    Completion.portPath_internal z ip.2.val (by rw [size];exact n) (shape ip.1)
  have next (ip) : ((path ip).getLast (ne ip)).Compatible ((path (σ ip)).head (ne _)) := by
    change ((Completion.portPath rs[ip.1.val] z ip.2.val).getLast _).tail =
      ((Completion.portPath rs[(σ ip).1.val] z (σ ip).2.val).head _).head
    rw [Completion.portPath_last_tail z (by rw [size];exact n) (shape ip.1)
          (by rw [size];exact ip.2.isLt),
        Completion.portPath_head z (by rw [size];exact n) (shape (σ ip).1)
          (by rw [size];exact (σ ip).2.isLt)]
    have port : (σ ip).2.val = portTarget rs[ip.1.val] ip.2.val :=
      rowPortSuccessor_snd_val p _ n _ size ip
    have row : (σ ip).1.val = (ip.1.val+1)%rs.length :=
      rowPortSuccessor_fst_val p _ n _ ip
    rw [port]
    simp only [row]
    rw [closedTrail_getElem_compatible c ip.1]
  obtain ⟨ts,good,e,len⟩ := rowPortSuccessor_counted_path_assembly rs p h n
    (fun _ a => (ok _ a).1) (fun _ a => (ok _ a).2) path ne inside next
  exact ⟨ts,good,e.trans (completed_inventory _ _ _ n ok),by
    rw [len]; exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)⟩

end Barrier.Assemble

