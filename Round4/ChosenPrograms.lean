import Round4.ContourSupply
import Round4.StageAlphabet
import Round4.SameCircleRows

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair Round4.RendererRanks CoefficientTwoPrecision
open MacroCatalogue FiniteRoles PhysicalJointStates BatchPrefixes SuperpermutationUpperBound
open SourceFamilyAdapter SourceAdvancement SourceUniverse
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ↪ K} {controls old : List Nat}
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
  cut : ZMod M
  program : List Macro
  batches : batchCount program=M
  normals : d+2+1∣normalCount program
  proper : Macro.parking true∉program
  traces : ∀ u : Nat, Realized controls old (A.bg (cellLine A i) (cellGuards A i))
    (fun c => A.embed (point x (cellLine A i) c)) (FiniteRoles.execute (offsetWord (d+2) (391*u)) (cellAxis A i))
    (cellShape A i) ⟨cut.val,cut.val_lt⟩ program
  safe : ∀ (u n : Nat), n<(FiniteProgram.word (d+2) program).length → ∀ (b : Neighbour x (cellLine A i)) (j : Fin (d+2)),
    (cut+(n/(d+2):Nat),(sharedRole (cellAxis A i) b,j.rev.val))∈stationaryFlags A.embed (cellShape A i) r h
        (sharedRole (cellAxis A i)) (fun j => j.rev.val) (cellGuards A i) (fun b => cats b.val) →
    FiniteRoles.execute ((FiniteProgram.word (d+2) program).take n)
      (FiniteRoles.execute (offsetWord (d+2) (391*u)) (cellAxis A i)) (some j.rev)≠sharedIndex b

theorem cell_program (rk : d+3=r) (hr : 4096≤r) (period : 391∣r) (aligned : r∣M)
    (deep : 1000000000000*r^6≤M) (raw : RawGeometry r h (cellShape A i))
    (positive : 0<old.length) (nd : (controls++old).Nodup) (sat : 9∉controls++old) : Nonempty (CellProgram A i) := by
  classical
  have good := (Finset.mem_filter.mp i.2.2.property).2
  obtain ⟨cut,p,hb,hn,ok,traces,safe⟩ := survivor_contours A.embed _ raw rk hr period aligned deep (cellGuards A i)
    (fun b => cats b.val) _ good controls old positive nd sat _ (A.apart _ _) (A.support _ _)
    (fun c => A.active (point x (cellLine A i) c)) (A.projection _ _)
  exact ⟨⟨cut,p,hb,rk ▸ hn,ok,traces,safe⟩⟩

variable {A i} (P : CellProgram A i)

abbrev executing (u n : Nat) := FiniteRoles.execute ((FiniteProgram.word (d+2) P.program).take n)
  (FiniteRoles.execute (offsetWord (d+2) (391*u)) (cellAxis A i))

/-- Geometry and the actual engine state of one emitted row of a chosen
program. Indexing keeps the cell's program fixed across all its offsets. -/
structure Emitted (u : Nat) (row : Row Nat) where
  n : Nat
  proper : n<(FiniteProgram.word (d+2) P.program).length
  F : Frame Nat d M
  rowEq : F.literal=row.base
  background : F.bg=A.bg (cellLine A i) (cellGuards A i)
  shape : F.shape=cellShape A i
  time : F.shift=P.cut+(n/(d+2):Nat)
  sweep : SweepMask F.phase
  bits : ∀ j, F.phase j=prefixPhases (FiniteProgram.batches (d+2) P.program) n j.rev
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
  obtain ⟨C,gap,sweeps,fg,tr,rows,_,distinct,_,insertions,charge,ports,floor⟩ := P.traces u
  refine ⟨⟨C,?_,distinct,insertions,charge,ports,floor⟩⟩
  intro row mem; rw [rows] at mem
  let labels := (point x (cellLine A i)).trans A.embed
  obtain ⟨n,lt,F,actual,bg,shape,clock,sweep,bits,names⟩ := traced_frame (A.bg _ _) labels
    (A.apart _ _) _ _ raw _ P.program P.proper gap sweeps fg tr 9 row mem
  exact ⟨⟨n,lt,F,actual,bg,shape,by simpa only [ZMod.natCast_zmod_val] using clock,sweep,bits,names⟩⟩

end Round4.AffineBlocks

