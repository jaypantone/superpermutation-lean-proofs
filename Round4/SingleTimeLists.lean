import Round4.FrozenPhases
import Round4.NativeDecoder
import Round4.ExactPrefixes

namespace Round4.RendererRanks
open Finset Round4.Catalogue
variable {M d r h g : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- Inserting one mobile shifts a suffix of the stationary ranks.
The cut is determined by the number of tracked names before the mobile;
it has at most one more value than the number of stationary names. -/
theorem threshold_code {I : Type} [Fintype I] (rank pos : I → Nat) (unique : Function.Injective rank)
    (order : ∀ i j, pos i≤pos j → rank i≤rank j) (gap : Nat) :
    ∃ cut : Fin (Fintype.card I+1), ∀ i, pos i<gap ↔
      (univ.filter (fun l => rank l<rank i)).card<cut.val := by
  classical
  let before := univ.filter (fun i => pos i<gap)
  have small : before.card≤Fintype.card I := by simpa using card_le_univ before
  refine ⟨⟨before.card,by omega⟩,fun i => ?_⟩
  have iff (j i) : pos j<pos i ↔ rank j<rank i := by
    refine ⟨fun lt => lt_of_le_of_ne (order j i lt.le) (fun eq => lt.ne (congrArg pos (unique eq))),?_⟩
    intro lt; by_contra! no; exact lt.not_ge (order i j no)
  by_cases early : pos i<gap
  · refine ⟨fun _ => card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩),fun _ => early⟩
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _,((iff j i).mpr (mem_filter.mp hj).2).trans early⟩
    · intro eq
      have inB : i∈before := mem_filter.mpr ⟨mem_univ _,early⟩
      rw [← eq] at inB; exact (Nat.lt_irrefl _) (mem_filter.mp inB).2
  · have sub : before⊆univ.filter (fun l => rank l<rank i) := by
      intro j hj; exact mem_filter.mpr ⟨mem_univ _,(iff j i).mp ((mem_filter.mp hj).2.trans_le (by omega))⟩
    exact ⟨fun h => False.elim (early h),fun lt => False.elim (lt.not_ge (card_le_card sub))⟩

def observedSet {I : Type} [Fintype I] (M : Nat) (rank : I → Nat) (cut : Nat) : Finset (ZMod M) :=
  univ.image fun i => ((rank i+(if (univ.filter (fun l => rank l<rank i)).card<cut then 0 else 1):Nat):ZMod M)

/-- One exact-time list. The shape, guard placement, foreign mobile and
shared slot are fixed. The current frame may use *any* Boolean phases.
The foreign translation and proper sweep prefix may vary. -/
def SingleTime (q : Shape (d+1) M) (t : ZMod M) (j u : Fin (d+2)) (y : Fin (d+2) → Fin M)
    (v : Shape (d+1) M) : Prop :=
  ∃ (p : Fin (d+2) → Bool) (cut : Fin (d+3)) (s : Prefix (d+1)) (a : ZMod M),
    fullSites v s.mask a=observedSet M (frozenRank q t j u y p) cut.val

/-- On an uncrowded time, at most eight times r foreign shapes can
occur across both sweeps, every mobile insertion, every mark, and every
translation. The critical bits are fixed before sampling the catalogue. -/
theorem single_time_count (q : Shape (d+1) M) (raw : RawGeometry r h q) (t : ZMod M)
    (j u : Fin (d+2)) (y : Fin (d+2) → Fin M) (stock : Finset (Shape (d+1) M))
    (geom : ∀ v∈stock, GapShape g v) (gp : 0<g) (size : 2*(d+2)<M)
    (sparse : (univ.filter (fun l => ∃ x∈univ.image y, (((q l).val:ZMod M)+t).val=x.val)).card≤1) :
    (stock.filter (SingleTime q t j u y)).card≤8*(d+3) := by
  classical
  let A := stock.filter (SingleTime q t j u y)
  let crit := critical q t j (univ.image y)
  have enough := critical_size raw t j (univ.image y) sparse
  have wit (v : A) := (show SingleTime q t j u y v.val from (mem_filter.mp v.property).2)
  choose p c s a eq using wit
  let code (v : A) : (crit → Bool) × Fin (d+3) := (fun l => p v l.val,c v)
  have one : Function.Injective code := by
    intro v w equal; apply Subtype.ext
    have phases (l) (hl : l∈crit) : p v l=p w l := congrFun (congrArg Prod.fst equal) (⟨l,hl⟩ : crit)
    have cuts : c v=c w := congrArg Prod.snd equal
    apply native_shape_unique (geom _ (mem_filter.mp v.property).1) (geom _ (mem_filter.mp w.property).1)
      gp size (s v) (s w) (a v) (a w)
    rw [eq,eq,frozen_agrees raw t j u y (p v) (p w) phases,cuts]
  have bound := Fintype.card_le_of_injective code one
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  apply bound.trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) enough)

end Round4.RendererRanks

