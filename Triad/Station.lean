import Triad.RootedOrders
import Triad.Ride

/-! Stationary full orders. A point remembers the complete
interleaving of the residents with outside letters. -/
namespace Barrier.Lift
noncomputable section
open scoped Classical
open Assemble Gap Finset

structure Point (α : Type) (g : ℕ) where
  A : Plan α g
  W : Gaps α g
  x : α

def Trip.point {α : Type} {g : ℕ} (T : Trip α g) : Point α g := ⟨T.A,T.W,T.x⟩
def Trip.afterTurn {α : Type} {g : ℕ} (T : Trip α g) : Point α g :=
  ⟨T.A,T.advance,T.toPair.a⟩

variable {α : Type} {β : ℕ → Type} {a : List α} {o x : α} {G : α→Bool} {g i : ℕ}
  {F : Fleet α β} {R : Relays β g} {A : Plan α g} {W Z : Gaps α g}
  {j : Fin g} {u v : List α} {M : Mask g}

namespace Point
def line (P : Point α g) := word P.A P.W
def body (P : Point α g) := P.x::P.line
def rows (k : ℕ) (P : Point α g) :=
  (range (k-1)).image fun n => put P.line P.x (n+1)

structure Sound (F : Fleet α β) (a : List α) (o : α) (P : Point α g) (i : ℕ) : Prop where
  clean : Clean F.anchor P.A P.W
  root : rooted o P.line
  perm : P.body.Perm a
  mobile : F.belongs i P.x=true

structure Admitted (F : Fleet α β) (R : Relays β g) (a : List α) (o : α)
    (P : Point α g) (i : ℕ) (M : Mask g) : Prop extends Sound F a o P i where
  claim : R.Claim F.count i M (F.data P.W)
  pick : R.select i M (F.data P.W i) (F.name i P.x)

variable {P : Point α g} {k : ℕ}
theorem size (P : Point α g) (k : ℕ) : (rows k P).card≤k-1 :=
  card_image_le.trans (card_range _).le

theorem card_line (p : P.body.Perm a) : P.line.length=a.length-1 := by
  rw [←p.length_eq,body,List.length_cons,Nat.add_sub_cancel]

theorem at_gap (d : W j=u++v) (p : (x::word A W).Perm a) :
    word A (Function.update W j (u++x::v)) ∈ rows a.length ⟨A,W,x⟩ := by
  have b := (inside A W j (n:=u.length) (by rw [d,List.length_append];omega)).bounds
  have h : (word A W).length=a.length-1 := card_line (P:=⟨A,W,x⟩) p
  unfold rows
  exact mem_image.mpr ⟨offset A W j u.length-1,mem_range.mpr (by omega),by
    rw [Nat.sub_add_cancel b.1]
    exact map_put x d⟩

theorem Sound.ready (h : Sound F a o P i) (n : a.Nodup) : Lift.ready P.line P.x :=
  h.perm.nodup_iff.mpr n

theorem Sound.ordered (h : Sound F a o P i) (e : o∈a) :
    rows a.length P⊆orders a o := by
  intro D m
  obtain ⟨s,_,rfl⟩ := mem_image.mp m
  exact (mem_orders e).mpr ⟨h.root.put _ (by omega) _,(put_perm _ _ _).trans h.perm⟩

end Point
end
end Barrier.Lift

