import Triad.FlatSet

/-! The finite set of free register choices. Phase vectors are
nonzero on every active coordinate and fixed off the finite set.
The linear choice j+20 of phase length suffices. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
open Finset
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

@[irreducible] def kinds := 4102
@[irreducible] def times := range 64
theorem mem_times : i∈times ↔ i<64 := by rw [times,mem_range]
@[irreducible] def stages (H : ℕ) := range kinds ×ˢ range (H+1)
def heads : Finset Header := pad (times ×ˢ range kinds)
def width (j : ℕ) := j+20
def phaseDeck (H : ℕ) := rangeSet (stages H) (fun u => strings (width u.2)) (fun _ => 1)
def options (H : ℕ) :=
  rangeSet (stages H) (fun u => (strings (width u.2)).erase 0) (fun _ => 1)
@[irreducible] def entries (H : ℕ) := times ×ˢ Icc 1 H
def files (H : ℕ) : Finset File := pad (entries H)

def lamps (K : Arity) (H : ℕ) :=
  ((range (H+2)) ×ˢ (rangeSet (Icc 1 H) (fun i => range (K i+1)) (fun _ => 0))).image
    (fun x => Lamp.mk x.1 x.2)
def lights (K : Arity) (H : ℕ) : Finset Lights := pad (lamps K H)

theorem edge_mem (a : Proper K c.H p) (lo : p.d≤h) (hi : h≤c.H) : whereAt p h∈lamps K c.H := by
  let v := if h=p.d then p.d+1 else h
  have t : p.d<v := by unfold v;split <;> omega
  have b : v<c.H+2 := by unfold v;split <;> omega
  refine mem_image.mpr ⟨(v,fun i => if v≤ i then p.addr i else 0),?_,rfl⟩
  refine mem_product.mpr ⟨mem_range.mpr b,in_range.mpr ⟨?_,?_⟩⟩
  · intro i e
    have u := (mem_Icc.mp e).2
    rw [mem_range]
    dsimp
    split
    · exact Nat.lt_succ_of_lt (a.allowed i (by omega) u)
    omega
  intro i e
  have l := a.legal.level
  simp only [mem_Icc,not_and] at e
  dsimp
  split
  · exact a.normal _ (by omega)
  rfl

theorem pad_change {B ι : Type} [Zero B] [Fintype B] {v u : ι → B} {I : Finset ι}
    (e : ∀ i∉I, v i=u i) : v∈pad I ↔ u∈pad I := by
  rw [pad_mem,pad_mem]
  exact forall_congr' fun i => forall_congr' fun r => by rw [e i r]

theorem never_zero {I : Finset Phase} {v : Phase → Finset Stream} {B : Latent}
    (b : B∈rangeSet I (fun p => (v p).erase 0) (fun _ => 1)) (p : Phase) : B p≠0 := by
  rw [in_range] at b
  by_cases t : p∈I
  · have z := b.1 p t
    rw [mem_erase] at z
    exact z.1
  rw [b.2 _ t]
  exact one_ne_zero

theorem edit {I : Finset Entry} {p : Entry} (h : p∈I) (R : File) (m : Message) :
    Function.update R p m∈pad I ↔ R∈pad I := by
  apply pad_change
  intro i l
  have t : i≠p := by rintro rfl;exact l h
  exact Function.update_of_ne t _ _

def stock (K : Arity) (c : Config) : Stock K c where
  phases := options c.H
  lights := lights K c.H
  files := files c.H
  live := by
    intro B h p
    unfold options at h
    exact never_zero (B:=B) (v:=fun u => strings (width u.2)) (I:=stages c.H) h p
  lit := by
    intro p a j u v L
    exact pad_change fun b e => raised_elsewhere _ (by rintro rfl;exact e (edge_mem a u v))
  file := by
    intro t a j u v R m
    have p : (t,j)∈entries c.H := by rw [entries,mem_product];exact ⟨mem_times.mpr a,mem_Icc.mpr ⟨u,v⟩⟩
    unfold files
    exact edit (I:=entries c.H) (p:=(t,j)) p R m

end
end Barrier.Lift.Wiring

