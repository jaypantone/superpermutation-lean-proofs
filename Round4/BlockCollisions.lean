import Round4.GuardNames
import Round4.AffineBlocks
import Round4.RendererRanks

namespace Round4.AffineBlocks
open Finset Real Round4.Catalogue Round4.RendererRanks Round4.GuardSampling
variable {α K : Type} [DecidableEq α] [Field K] [Fintype K] [DecidableEq K]
variable {M d r h : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

abbrev Guards (x : Fin (d+3) ≃ Option K) (a : Line K) := ↥(block x a)ᶜ

def site {S : Type} (w : S ↪ Sites M) (i : S) : Fin M := ⟨(w i).val.val,(w i).val.val_lt⟩

/-- The other row has a mobile and marked resident chosen from the specified
affine block. Its remaining resident names occur in this guard placement. -/
def GuardOnlyHit (x : Fin (d+3) ≃ Option K) (a : Line K) (embed : Point (d+3) K ↪ α)
    (r h : Nat) (w : Guards x a ↪ Sites M) : Prop :=
  ∃ (F G : Frame α d M) (b : Line K) (roles : Option (Fin (d+2)) ≃ Fin (d+3)),
    RawGeometry r h F.shape ∧ RawGeometry r h G.shape ∧ BalancedShape r F.shape ∧
    BalancedShape r G.shape ∧ F.bg 0=G.bg 0 ∧ F.literal.IsRotated G.literal ∧
    (∀ p, F.bg (site w p)=embed p.val) ∧
    (∀ j, G.label j=embed (point x b (roles j))) ∧
    (∀ i : Fin (d+2), point x b (roles (some i)) ∉ block x a)

private abbrev Choice (x : Fin (d+3) ≃ Option K) (a : Line K) :=
  { c : Line K × Fin (d+3) × Fin (d+2) //
    ∀ i, point x c.1 (c.2.1.succAbove i) ∉ block x a }

private def stationaryNames {x : Fin (d+3) ≃ Option K} {a : Line K} (c : Choice x a) :
    Fin (d+2) ↪ Guards x a where
  toFun i := ⟨point x c.val.1 (c.val.2.1.succAbove i), mem_compl.mpr (c.property i)⟩
  inj' := fun _ _ eq => (c.val.2.1.succAbove_right_injective)
    ((point x c.val.1).injective (congrArg Subtype.val eq))

private theorem coordinates {x : Fin (d+3) ≃ Option K} {a : Line K} (c : Choice x a) :
    let S := Guards x a
    let O := Fin (Fintype.card S-(d+1))
    ∃ (e : O ⊕ Fin (d+1) ≃ S) (mark : O),
      e (.inl mark)=stationaryNames c c.val.2.2 ∧
      ∀ j, e (.inr j)=stationaryNames c (c.val.2.2.succAbove j) := by
  let ordinary : Fin (d+1) ↪ Guards x a :=
    ⟨fun j => stationaryNames c (c.val.2.2.succAbove j),
      (stationaryNames c).injective.comp c.val.2.2.succAbove_right_injective⟩
  exact split_names ordinary (stationaryNames c c.val.2.2) (by
    rintro ⟨i,eq⟩; exact c.val.2.2.succAbove_ne i ((stationaryNames c).injective eq))

set_option maxHeartbeats 1000000 in
/-- A single original-law bound covers disjoint blocks and the orientation
of two meeting blocks in which the common control is the foreign mobile. -/
theorem guard_only_collision_budget {J m : Nat} (s : SampleScale r M d h J)
    (x : Fin (d+3) ≃ Option K) (a : Line K) (embed : Point (d+3) K ↪ α)
    (many : d+1 ≤ Fintype.card (Guards x a)) (stage : M=m+Fintype.card (Guards x a)) (mp : 0<m)
    (overhead : (r:ℝ)*(4*r+Fintype.card (Guards x a)+2)/M≤0.009) :
    let Ω := Guards x a ↪ Sites M
    let hits := (univ : Finset Ω).filter (GuardOnlyHit x a embed r h)
    (m:ℝ)*hits.card ≤ 80*(Fintype.card K:ℝ)^2*(r:ℝ)*√(r:ℝ)*Fintype.card Ω := by
  classical
  let S := Guards x a
  let O := Fin (Fintype.card S-(d+1))
  let Ω := S ↪ Sites M
  let choices := (univ : Finset (Choice x a))
  choose e mark mark_name ordinary_name using (coordinates (x := x) (a := a))
  let order (c : Choice x a) : Ω ≃ GuardDraw O d M :=
    Equiv.embeddingCongr (e c).symm (Equiv.refl _)
  let bad := (univ : Finset Ω).filter (GuardOnlyHit x a embed r h)
  let big := (univ : Finset Ω).filter (fun w => ∃ c∈choices, LiteralHit α r h (order c w) (mark c))
  have inc : bad ⊆ big := by
    intro w hw
    have event : GuardOnlyHit x a embed r h w := (mem_filter.mp (show w ∈ (univ : Finset Ω).filter (GuardOnlyHit x a embed r h) from hw)).2
    obtain ⟨F,G,b,roles,rf,rg,bf,bg,anc,col,atGuard,labels,guards⟩ := event
    obtain ⟨v,perm,hv,hp⟩ := roles_without_mobile_mark roles
    have ok (i) : point x b ((roles none).succAbove i) ∉ block x a := by
      obtain ⟨j,hj⟩ := roles.surjective ((roles none).succAbove i)
      cases j with
      | none => exact False.elim ((roles none).succAbove_ne i hj.symm)
      | some j => rw [← hj]; exact guards j
    let c : Choice x a := ⟨(b,roles none,v),ok⟩
    refine mem_filter.mpr ⟨mem_univ _,c,mem_univ _,F,G,perm,rf,rg,bf,bg,anc,col,?_,?_⟩
    · change F.bg (site w (e c (.inl (mark c)))) = G.label (some 0)
      rw [mark_name,atGuard,labels]; exact congrArg embed (congrArg (point x b) hv)
    · intro j; change F.bg (site w (e c (.inr (perm j)))) = G.label (some j.succ)
      rw [ordinary_name,atGuard,labels]; exact congrArg embed (congrArg (point x b) (hp j))
  have count : choices.card ≤ (Fintype.card K)^2*r := by
    let key (c : Choice x a) : Line K × Fin (d+2) := (c.val.1,c.val.2.2)
    have mobile (c : Choice x a) i (h : point x c.val.1 i ∈ block x a) : i=c.val.2.1 := by
      by_contra ne
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
      exact c.property j h
    have inj : Function.Injective key := by
      intro c u e
      have eq : c.val.1=u.val.1 := congrArg (fun p : Line K × Fin (d+2) => p.1) e
      obtain ⟨i,hit⟩ := meeting x c.val.1 a
      have hit' : point x u.val.1 i ∈ block x a := eq ▸ hit
      exact Subtype.ext (Prod.ext eq (Prod.ext ((mobile c i hit).symm.trans (mobile u i hit')) (congrArg (fun p : Line K × Fin (d+2) => p.2) e)))
    have hb : choices.card ≤ (Fintype.card K*Fintype.card K)*(d+2) := by
      simpa [choices,Line] using Fintype.card_le_of_injective key inj
    exact hb.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (by have := s.labels; omega))
  have total : Fintype.card S=Fintype.card O+d+1 := by
    have fit : d+1≤Fintype.card S := many
    simp only [O,Fintype.card_fin]; omega
  have limit := literal_collision_budget (α := α) s total stage mp overhead (Fintype.card K) choices count order mark
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc)) (by positivity)).trans limit

omit [Fintype K] in
/-- In an affine grid, distinct blocks with the common control mobile on
the foreign side have every one of their stationary controls in the guard set. -/
theorem guards_of_shared_mobile (x : Fin (d+3) ≃ Option K) {a b : Line K} (ne : a≠b)
    (roles : Option (Fin (d+2)) ≃ Fin (d+3)) (onLine : point x b (roles none)∈block x a) :
    ∀ i : Fin (d+2), point x b (roles (some i)) ∉ block x a := by
  intro i hi
  have inB (j) : point x b j∈block x b := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have eq := card_le_one.mp (overlap x a b ne) _ (mem_inter.mpr ⟨hi,inB _⟩) _ (mem_inter.mpr ⟨onLine,inB _⟩)
  exact Option.some_ne_none i (roles.injective ((point x b).injective eq))

end Round4.AffineBlocks
