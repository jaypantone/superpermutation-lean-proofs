import Triad.FromCatalogue
import Mathlib.Data.Finset.Prod

/-! Compare full stationary states times insertion positions with
rooted circular orders times marked track letters. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Finset Assemble
variable {α : Type} {β : ℕ→Type} {a D : List α} {o x : α} {g i j m r c : ℕ}
  {F : Fleet α β} {R : Relays β g} {P Q : Point α g} {B : Catalogue β g}
  {k : Fin g} {M N : Mask g} {L : List (Edge α g)} {E : Edge α g}

def residents (F : Fleet α β) (a : List α) (i : ℕ) := (a.filter (F.belongs i)).toFinset

theorem members (h : x∈residents F a i) : x∈a ∧ F.belongs i x=true :=
  List.mem_filter.mp (List.mem_toFinset.mp h)

theorem finite_points (F : Fleet α β) (a : List α) (o : α) (i g : ℕ) :
    {P : Point α g | P.Sound F a o i}.Finite := by
  refine Set.Finite.of_injOn (f:=Point.body) ?_ ?_ a.permutations.toFinset.finite_toSet
  · intro P h
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (show P.Sound F a o i from h).perm)
  intro P p Q q e
  exact Point.Sound.unique p q e

def station (F : Fleet α β) (a : List α) (o : α) (i g : ℕ) :=
  (finite_points F a o i g).toFinset

theorem mem_station : P∈station F a o i g ↔ P.Sound F a o i := Set.Finite.mem_toFinset _

def expand (P : Point α g) (m : ℕ) := put P.line P.x (m+1)
def expandPair (e : Point α g × ℕ) := (expand e.1 e.2,e.1.x)

theorem Point.Sound.inside (_h : P.Sound F a o i) (e : m<a.length-1) :
    expand P m∈P.rows a.length := mem_image.mpr ⟨_,mem_range.mpr e,rfl⟩

theorem Point.Sound.member (h : P.Sound F a o i) : P.x∈residents F a i :=
  List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h.perm.mem_iff.mp List.mem_cons_self,h.mobile⟩)

theorem expand_maps (e : o∈a) :
    Set.MapsTo (@expandPair α g) (↑(station F a o i g ×ˢ range (a.length-1)))
      (↑(orders a o ×ˢ residents F a i)) := by
  rintro ⟨P,t⟩ d
  obtain ⟨u,v⟩ := mem_product.mp d
  have h := mem_station.mp u
  exact mem_product.mpr ⟨h.ordered e (h.inside (mem_range.mp v)),h.member⟩

theorem expand_inj (n : a.Nodup) :
    Set.InjOn (@expandPair α g) (↑(station F a o i g ×ˢ range (a.length-1))) := by
  rintro ⟨P,t⟩ p ⟨Q,l⟩ q z
  obtain ⟨u,v⟩ := mem_product.mp p
  obtain ⟨w,y⟩ := mem_product.mp q
  have h := mem_station.mp u
  have b := mem_station.mp w
  have k : t+1≤P.line.length := by rw [Point.card_line h.perm]; exact mem_range.mp v
  have r : l+1≤Q.line.length := by rw [Point.card_line b.perm]; exact mem_range.mp y
  change (expand P t,P.x)=(expand Q l,Q.x) at z
  obtain ⟨e,x⟩ := Prod.mk.inj z
  unfold expand at e
  rw [←x] at e
  obtain ⟨s,j⟩ := same k (h.ready n) e r
  exact Prod.ext (h.unique b (by rw [Point.body,Point.body,x,s])) (Nat.succ.inj j)

theorem station_bound (n : a.Nodup) (e : o∈a) :
    (station F a o i g).card*(a.length-1)≤volume a.length*(residents F a i).card := by
  have h := card_le_card_of_injOn _ (expand_maps (F:=F) (g:=g) (i:=i) e) (expand_inj n)
  rwa [card_product,card_product,card_range,orders_card n e] at h

end
end Barrier.Lift

