import Round4.ChosenPrograms
import Round4.BlockProjection

namespace Round4.AffineBlocks
open Round4.Catalogue Round4.GuardSampling Round4.PeriodicRepair Round4.RendererRanks CoefficientTwoPrecision
open MacroCatalogue FiniteRoles PhysicalJointStates BatchPrefixes SuperpermutationUpperBound
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M] {x : Fin (d+3) ↪ K} {controls old : List Nat}
variable {E : Finset (Equiv.Perm (Fin (d+2)))} {cats : Line K → Finset (Shape (d+1) M)}
variable {A : StageAlphabet x controls old M}

private theorem emitted_line {i j : Cell A r h E cats} {P : CellProgram A i} {Q : CellProgram A j}
    {u v : Nat} {f g : Row Nat} (F : Emitted P u f) (G : Emitted Q v g)
    (valid : ∀ a, ∀ q∈cats a, RawGeometry r h q ∧ BalancedShape r q)
    (hit : F.F.literal.IsRotated G.F.literal) : cellLine A i=cellLine A j := by
  classical
  by_contra ne
  have good : RawGeometry r h F.F.shape ∧ BalancedShape r F.F.shape := by rw [F.shape]; exact valid _ _ i.2.1.property
  have good' : RawGeometry r h G.F.shape ∧ BalancedShape r G.F.shape := by rw [G.shape]; exact valid _ _ j.2.1.property
  obtain ⟨nb,k,_,resident,flag⟩ := cross_block_flag ne A.embed F.F G.F good.1 good'.1 good.2 good'.2
    (cellGuards A i) (cellGuards A j) ((reverseRoles _).trans (executing P u F.n))
    ((reverseRoles _).trans (executing Q v G.n))
    (fun t => by rw [F.background]; exact A.guards ..) (fun t => by rw [G.background]; exact A.guards ..)
    F.names G.names (by rw [F.background,G.background]; exact (A.anchor ..).trans (A.anchor ..).symm) hit G.sweep
    ((Finset.mem_filter.mp i.2.2.property).2.1) ((Finset.mem_filter.mp j.2.2.property).2.1) cats
    (G.shape ▸ j.2.1.property) (sharedRole (cellAxis A i)) (fun k => k.rev.val)
  have hs : point x nb.val (sharedIndex nb)∈block x (cellLine A i) := nb.property.2.choose_spec
  have coord : point x nb.val (sharedIndex nb)=point x (cellLine A i) (sharedIndex nb) :=
    Prod.ext rfl ((mem_block ..).mp hs)
  rw [F.time,F.shape] at flag
  apply P.safe u F.n F.proper nb k flag
  apply (point x (cellLine A i)).injective; apply A.embed.injective
  exact (F.names (some k)).symm.trans (resident.trans (congrArg A.embed coord))

/-- A common literal cyclic row recovers its entire index in the chosen
grid inventory, including the circle, the placement and the retained offset. -/
theorem contour_index_unique (P : ∀ i : Cell A r h E cats, CellProgram A i)
    (valid : ∀ a, ∀ q∈cats a, RawGeometry r h q ∧ BalancedShape r q)
    (compatible : ∀ a, ∀ q∈cats a, ∀ q'∈cats a, q≠q' → ∀ dir dir' n n' z z',
      ((sweepSites q dir n z)∩(sweepSites q' dir' n' z')).card<d+1)
    (sign : ∀ σ∈E, ∀ τ∈E, Equiv.Perm.sign (circlePerm (axis σ))=Equiv.Perm.sign (circlePerm (axis τ)))
    (rk : d+3=r) (large : 3≤d+2) (odd : Odd r) (nontrivial : (0:ZMod M)≠1)
    (i j : Cell A r h E cats) (u v : Fin (r/391)) {f g : Row Nat}
    (F : Emitted (P i) u f) (G : Emitted (P j) v g) (hit : f.base.IsRotated g.base) :
    (i,u)=(j,v) := by
  classical
  have coll : F.F.literal.IsRotated G.F.literal := by rwa [F.rowEq,G.rowEq]
  have lines := emitted_line F G valid coll
  rcases i with ⟨⟨a,σ⟩,q,w⟩
  rcases j with ⟨⟨b,τ⟩,t,y⟩
  change a=b at lines; subst b
  have raw : RawGeometry r h F.F.shape := F.shape ▸ (valid _ _ q.property).1
  have raw' : RawGeometry r h G.F.shape := G.shape ▸ (valid _ _ t.property).1
  obtain ⟨guards,shapes⟩ := block_projection A a w.val y.val F.F G.F raw raw' F.background G.background
    ((reverseRoles _).trans (executing _ _ F.n)) ((reverseRoles _).trans (executing _ _ G.n))
    F.names G.names F.sweep G.sweep (by rw [F.shape,G.shape]; exact compatible a q.val q.property t.val t.property) coll
  have shapeEq : q=t := Subtype.ext (F.shape.symm.trans (shapes.trans G.shape))
  subst t
  have wEq : G.F.bg=F.F.bg := G.background.trans ((congrArg (A.bg a) guards.symm).trans F.background.symm)
  obtain ⟨gap,dir,bits,read⟩ := program_circle _ (391*u.val) _ (P _).proper F.n F.proper
  obtain ⟨gap',dir',bits',read'⟩ := program_circle _ (391*v.val) _ (P _).proper G.n G.proper
  have axes := same_circle_rows F.F G.F raw large nontrivial (rk ▸ odd) wEq shapes.symm
    ((point x a).trans A.embed) _ _ (axis σ.val) (axis τ.val) F.names G.names gap gap' dir dir'
    (fun k => by simpa only [F.bits,Fin.rev_rev] using bits k)
    (fun k => by simpa only [G.bits,Fin.rev_rev] using bits' k)
    read read' (by simp) (sign _ σ.property _ τ.property) coll
  have axesEq : σ=τ := Subtype.ext (axis_injective axes)
  subst τ
  obtain rfl : w=y := Subtype.ext guards
  let offset (z : Fin (r/391)) : Fin (d+2+1) := ⟨391*z.val,by have hz := z.isLt; omega⟩
  let i : Cell A r h E cats := ⟨(a,σ),q,w⟩
  have same := row_offset_eq F.F G.F raw large wEq shapes.symm ((point x a).trans A.embed) (axis σ.val)
    (P i).program (P i).batches (P i).normals (offset u) (offset v) F.n G.n (P i).cut
    F.proper.le G.proper.le F.time G.time F.bits G.bits F.names G.names coll
  have eq : u=v := Fin.ext (by have := congrArg Fin.val same; dsimp only [offset] at this; omega)
  rw [eq]

end Round4.AffineBlocks
