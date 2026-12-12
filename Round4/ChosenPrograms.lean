import Round4.ContourSupply
import Round4.StageAlphabet
import Arrow.Same

variable [Wave.Plan]

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair Round4.RendererRanks CoefficientTwoPrecision
open MacroCatalogue FiniteRoles PhysicalJointStates BatchPrefixes SuperpermutationUpperBound
open SourceFamilyAdapter SourceAdvancement SourceUniverse
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ≃ Option K} {controls old : List Nat}
variable {E : Finset (Equiv.Perm (Fin (d+2)))} {cats : Line K → Finset (Shape (d+1) M)}

abbrev Cell (A : StageAlphabet x controls old M) (r h : Nat) (E : Finset (Equiv.Perm (Fin (d+2))))
    (cats : Line K → Finset (Shape (d+1) M)) := SurvivorIndex (x := x) A.embed r h E cats

variable (A : StageAlphabet x controls old M)
variable (i : Cell A r h E cats)

abbrev cellLine := i.1.1
abbrev cellAxis := axis i.1.2.val
abbrev cellShape := i.2.1.val
abbrev cellGuards := i.2.2.val

structure CellProgram where
  size : Arrow.Sized (d+2)
  pace : Arrow.Pace (d+3) M
  program : ℕ → Arrow.Clock (d+3) M
  sync : ∀ u, Arrow.Follows pace u (program u)
  traces : ∀ u : Nat, Realized controls old (A.bg (cellLine A i) (cellGuards A i))
    (fun c => A.embed (point x (cellLine A i) c)) (Arrow.state (cellAxis A i) ((program u).phase 0))
    (cellShape A i) 0 size (program u)
  safe : ∀ (u n : Nat), n<((program u).word size).length → ∀ (b : Neighbour x (cellLine A i)) (j : Fin (d+2)),
    (((n/(d+2):Nat):ZMod M),(sharedRole (cellAxis A i) b,j.rev.val))∈stationaryFlags A.embed (cellShape A i) r h
        (sharedRole (cellAxis A i)) (fun j => j.rev.val) (cellGuards A i) (fun b => cats b.val) →
    FiniteRoles.execute (((program u).word size).take n)
      (Arrow.state (cellAxis A i) ((program u).phase 0)) (some j.rev)≠sharedIndex b

theorem cell_program (rk : d+3=r) (hr : Wave.floor≤r) (period : Radius.period∣r) (aligned : r∣M)
    (deep : 2^120*r^3≤M) (hk : Arrow.Sized (d+2)) (raw : RawGeometry r h (cellShape A i))
    (positive : 0<old.length) (nd : (controls++old).Nodup) (sat : 9∉controls++old) : Nonempty (CellProgram A i) := by
  classical
  have good := (Finset.mem_filter.mp i.2.2.property).2
  obtain ⟨pace,p,ok⟩ := survivor_contours A.embed _ raw rk hr aligned deep hk (cellGuards A i)
    (fun b => cats b.val) _ good controls old positive nd sat _ (A.apart _ _) (A.support _ _)
    (fun c => A.active (point x (cellLine A i) c)) (A.projection _ _)
  exact ⟨⟨hk,pace,p,fun u => (ok u).1,fun u => (ok u).2.1,fun u => (ok u).2.2⟩⟩

variable {A i} (P : CellProgram A i)

abbrev executing (u n : Nat) := Arrow.running P.size (P.program u) n (cellAxis A i)

/-- Geometry and the actual engine state of one emitted row of a chosen
program. Each offset has its own program on the same partition. -/
structure Emitted (u : Nat) (row : Row Nat) where
  n : Nat
  proper : n<((P.program u).word P.size).length
  F : Frame Nat d M
  rowEq : F.literal=row.base
  background : F.bg=A.bg (cellLine A i) (cellGuards A i)
  shape : F.shape=cellShape A i
  time : F.shift=((n/(d+2):Nat):ZMod M)
  sweep : SweepMask F.phase
  bits : ∀ j, F.phase j=prefixPhases ((P.program u).batches P.size) n j.rev
  names : ∀ l, F.label l=A.embed (point x (cellLine A i) (executing P u n (reverseRoles (d+2) l)))

structure LocalContour (u : Nat) where
  contour : SourceContour (controls++old) (M+(d+2)-1)
  emitted : ∀ row∈contour.rows, Nonempty (Emitted P u row)
  distinct : contour.rows.Pairwise (fun f g => ¬f.base.IsRotated g.base)
  insertions : ∀ row∈contour.rows, InsertionAbove controls old row.base
  charge : (contour.rows.map Row.charge).sum=2*M*(d+2)
  ports : portGcd contour.rows (M+(d+2)-1)≤d+2
  floor : 25*(d+2-1)*M^2≤25*contour.rows.length+M^2

theorem local_contour (u : Nat) (raw : RawGeometry r h (cellShape A i)) : Nonempty (LocalContour P u) := by
  obtain ⟨C,gap,sweeps,fg,tr,rows,_,distinct,insertions,charge,ports,floor⟩ := P.traces u
  refine ⟨⟨C,?_,distinct,insertions,charge,ports,floor⟩⟩
  intro row mem; rw [rows] at mem
  let labels := (point x (cellLine A i)).trans A.embed
  obtain ⟨n,lt,F,actual,bg,shape,clock,sweep,bits,names⟩ := traced_frame (A.bg _ _) labels
    (A.apart _ _) _ _ raw 0 P.size (P.program u) gap sweeps fg tr 9 row mem
  exact ⟨⟨n,lt,F,actual,bg,shape,by simpa using clock,sweep,bits,names⟩⟩

end Round4.AffineBlocks
