import Triad.CompareEnd

/-! Verification at every assigned site. A list of requests is
formed independently of the marks of a realized trajectory. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t : ℕ} {D : Mount Display g s t} {A : Stock D.K D.c} {d : Width}
  {X Y V W : Badge} {p : Job} {i j h : ℕ} {w : Demand} {z : Box} {u : Display}

theorem any_turn (l : Sufficient A d) (r : Listed D A d) (m : allowed A d z u)
    (x : Badge.Good A X) (y : Badge.Good A Y)
    (e : printAt D.c d Y=printAt D.c d X+u) : D.Shift z u X Y := by
  have f := sub_eq_iff_eq_add'.mpr e
  rcases m with rfl|⟨s,p,h,V,W,w,a,b,t,rfl,_,rfl⟩|⟨i,f',rfl,V,W,w,a,b,t,_,rfl⟩
  · exact (impossible _ _ _ _ f).elim
  · exact .inl ⟨p,h,w,tree_shift l r x y a b t f⟩
  exact .inr ⟨i,end_shift l r x y a b t f⟩

def stable (S : Finset Display) (v : Display) := ∀ x∈S, ∀ a : Digit, x-a • v∈S

structure Space {K : Arity} {c : Config} (A : Stock K c) (d : Width) where
  deck : Finset Display
  room : deck.Nonempty
  write : ∀ X, Badge.Good A X → printAt c d X∈deck
  extra : stable deck spare
  diff : ∀ x∈deck, ∀ y∈deck, stable deck (y-x)

variable (C : Space A d)
def Space.encoder : Encoder Display := ⟨C.deck,C.room,printAt D.c d,readCounter D.c⟩

theorem Space.moves (m : allowed A d z u) : stable C.deck u := by
  rcases m with rfl|⟨_,_,_,V,W,_,a,b,_,_,_,rfl⟩|⟨_,_,_,V,W,_,a,b,_,_,rfl⟩
  · exact C.extra
  · exact C.diff _ (C.write _ a) _ (C.write _ b)
  exact C.diff _ (C.write _ a) _ (C.write _ b)

theorem Space.offset (l : Listed D A d) {α : Type} (tag : α → Triad.Tag s) W :
    ∀ x∈C.deck, x-D.P.total (fun _ u => u) tag W∈C.deck := by
  unfold Plot.total
  induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
  | empty => simp
  | @insert a t p ih =>
    intro x m
    rw [Finset.sum_insert p,add_comm,←sub_sub,Plot.credit]
    split
    · next b =>
      exact C.moves (l.listed _ _ _ _ _ b.choose_spec) _ (ih _ m) _
    rw [sub_zero]
    exact ih _ m

def Space.book (h : Sufficient A d) (l : Listed D A d) : D.Book A C.encoder where
  inc _ v := v
  issued := C.write
  read _ _ a b := h.inject a b
  clock _ a := readCounter_print a
  offset tag W := C.offset l tag W
  tree := by
    intro p h X Y w a b t
    rw [l.tree];exact tree_write a b t
  finish := by
    intro i X Y w a b t
    rw [l.tail];exact final_write a b t
  shift _ _ _ _ _ p _ _ a b := any_turn h l (l.listed _ _ _ _ _ p) a b

end
end Barrier.Lift.Wiring

