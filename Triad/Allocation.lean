import Triad.Raw
import Mathlib.Data.Finset.Sort

/-! The first t eligible pairs in each block determine the layer board. -/
namespace Triad.Board
noncomputable section
open Classical Finset
variable {s t M : ℕ} {α : Type*}

abbrev ListOfSites (s M : ℕ) := Block s → Finset (Fin M)
def qualified (T : Board α s M) (f : α → Tag s) : ListOfSites s M :=
  fun b => univ.filter fun i => T.Fit f (b,i)

@[simp] theorem mem_qualified (T : Board α s M) (f : α → Tag s) (b) (i) :
    i ∈ T.qualified f b ↔ T.Fit f (b,i) := by simp [qualified]

def Ample (t : ℕ) (q : ListOfSites s M) : Prop := ∀ b, t ≤ (q b).card

def first (q : ListOfSites s M) (h : Ample t q) : Scan s t M :=
  ⟨fun b i => (q b).orderEmbOfFin rfl (Fin.castLE (h b) i),
    fun b _ _ e => ((q b).orderEmbOfFin rfl).strictMono e⟩

theorem first_mem (q : ListOfSites s M) (h : Ample t q) (a : Site s t) :
    (first q h).index a.1 a.2 ∈ q a.1 :=
  orderEmbOfFin_mem _ _ _

def allocate (T : Board α s M) (t : ℕ) (q : ListOfSites s M) : Board α s t :=
  if h : Ample t q then T.choose (first q h) else ⟨T.mobile,fun _ => (T.mobile,T.mobile)⟩

theorem allocate_ready (T : Board α s M) (f : α → Tag s) (h : Ample t (T.qualified f)) :
    (T.allocate t (T.qualified f)).Ready f := by
  intro a
  rw [allocate,dite_eq_left h,test]
  exact (mem_qualified T f _ _).mp (first_mem _ h a)

theorem class_bound (T : Board α s M) (h : T.Separate)
    (F : Set (ListOfSites s M)) (full : ∀ q ∈ F, Ample t q)
    (A : Finset (α → Tag s)) (all : ∀ f, f ∈ A ↔ T.qualified f ∈ F)
    (K : ℕ) (size : ∀ c, (missed t c).card * 3^K < 3^t) :
    (A.filter fun f => ¬ ∃ a, (T.allocate t (T.qualified f)).emits f a).card *
      (3^s)^K ≤ A.card := by
  apply by_class A T.qualified (T.allocate t) K size
  intro q hq
  obtain ⟨f0,h0,rfl⟩ := mem_image.mp hq
  have good := full _ ((all f0).mp h0)
  rw [allocate,dite_eq_left good]
  obtain ⟨O,off⟩ := (T.separate_choose h (first _ good)).owner
  refine ⟨O,?_⟩
  intro f hf e p
  have eq : T.qualified (O.paint f p) = T.qualified f := by
    funext b
    ext i
    rw [mem_qualified,mem_qualified,T.fit_paint h _ O off]
  exact ⟨(all _).mpr (eq.symm ▸ (all f).mp hf),eq.trans e⟩

end
end Triad.Board

