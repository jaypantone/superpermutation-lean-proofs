import Triad.Spacing

/-! A simultaneous ordered placement for every section, prefix and slot
of any finite set of physical boxes. Gaps are given order coordinates,
so no unallocated slots need to be counted. -/
namespace Barrier.Circle
noncomputable section
open Timeline Timeline.Job Triad Finset
open scoped Classical

variable {s t : ℕ} {U : Type*} [Fintype U]

def atRank (d : ℕ) (u : U) (i : Site s t) :=
  join (join (join (join d (Fintype.equivFin U u)) i.1.level)
    (Fintype.equivFin (Tag s) i.1.name)) i.2

theorem atRank_lt {d e : ℕ} (lt : d<e) (u v : U) (i j : Site s t) :
    atRank d u i < atRank e v j :=
  join_lt (join_lt (join_lt (join_lt lt _ _) _ _) _ _) _ _

theorem atRank_inj {d e : ℕ} {u v : U} {i j : Site s t}
    (eq : atRank d u i=atRank e v j) : d=e ∧ u=v ∧ i=j := by
  obtain ⟨a,b⟩ := join_inj eq
  obtain ⟨c,f⟩ := join_inj a
  obtain ⟨g,k⟩ := join_inj c
  obtain ⟨r,p⟩ := join_inj g
  have n := (Fintype.equivFin (Tag s)).injective f
  refine ⟨r,(Fintype.equivFin U).injective p,Prod.ext ?_ b⟩
  obtain ⟨⟨l,t,pl⟩,i⟩ := i
  obtain ⟨⟨m,a,pm⟩,j⟩ := j
  simp only at k n
  cases k
  cases n
  rfl

def FloorOf (S : Finset Box) (U : Type*) [Fintype U] (s t : ℕ) : Floor U s t where
  inside z k := z ∈ S ∧ ∃ (u : U) (i : Site s t), k=atRank (ordinal S z) u i
  ordered p r h k x y a b lx ly e := by
    obtain ⟨live,u,i,rfl⟩ := lx
    obtain ⟨_,v,j,rfl⟩ := ly
    apply atRank_lt
    apply ordinal_lt live
    rw [realized p a,realized r b]
    exact e
  spot z := atRank (ordinal S z)
  depth z u i j l := join_lt (join_lt (by unfold join; exact Nat.add_lt_add_left l _) _ _) _ _
  index z u a i j l := Nat.add_lt_add_left l _

theorem injective_spots {S : Finset Box} {x y : Box} (l : x∈S) (m : y∈S)
    {u v : U} {i j : Site s t}
    (eq : (FloorOf S U s t).spot x u i = (FloorOf S U s t).spot y v j) :
    x=y ∧ u=v ∧ i=j := by
  obtain ⟨a,b,c⟩ := atRank_inj eq
  exact ⟨ordinal_inj l m a,b,c⟩

theorem displayed {α D : Type*} (P : Kit α U D s t) {p : Job} {H : ℕ}
    {S : Finset Box} (live : ∀ h, p.d ≤ h → h ≤ H → p.box h∈S) :
    P.Displayed (FloorOf S U s t) p H :=
  fun h lo hi u i _ => ⟨live h lo hi,u,i,rfl⟩

theorem terminal_bound {S : Finset Box} (u : U) (a : Site s t) :
    (FloorOf S U s t).toArena.Final (atRank ((S.card+1)*(S.card+1)) u a) := by
  rintro p h b _ ⟨_,v,i,rfl⟩
  have l : rankOn S (p.box h) ≤ S.card := card_le_card (filter_subset _ _)
  exact atRank_lt (join_lower (Nat.lt_succ_of_le l) (blockNo S (p.box h))) v u i a

/-- Compress any finite selection of coordinates, in particular the
ones actually allocated, into exactly their cardinality of positions. -/
def compress (S : Finset ℕ) (x : ℕ) := (S.filter (· < x)).card

theorem fits {S : Finset ℕ} {x : ℕ} (hx : x∈S) : compress S x < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun sub => ?_⟩
  exact Nat.lt_irrefl _ (mem_filter.mp (sub hx)).2

theorem compress_order {S : Finset ℕ} {x y : ℕ} (hx : x∈S) (_hy : y∈S) :
    compress S x < compress S y ↔ x<y := by
  constructor
  · intro l
    by_contra! e
    have u : S.filter (· < y) ⊆ S.filter (· < x) := by
      intro i h
      obtain ⟨h,v⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨h,Nat.lt_of_lt_of_le v e⟩
    exact l.not_ge (card_le_card u)
  intro lt
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro i h
    obtain ⟨h,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h,Nat.lt_trans v lt⟩
  intro sub
  exact Nat.lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hx,lt⟩))).2

end
end Barrier.Circle

