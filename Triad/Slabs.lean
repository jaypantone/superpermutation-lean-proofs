import Triad.SpacedBlocks

/-! Count fourteen independent labelled positions between a
distinguished checkpoint and its return. End exclusions reserve space
for the 28 adjusted letters. -/
namespace Barrier.Lap
noncomputable section
open Finset
open scoped Classical

abbrev Index := Fin 14
abbrev Blocks (b : ℕ) := Index → Fin b
variable {b : ℕ}
def pairs := (univ : Finset (Index × Index)).filter fun z => z.1<z.2

set_option maxHeartbeats 2000000 in
theorem pair_count : pairs.card=91 := by decide +kernel

def close (i j : ℕ) := i≤j+1 ∧ j≤i+1
def endBad (b : ℕ) := univ.filter fun i : Fin b => i.val<2 ∨ b<i.val+10
def neighbors (i : Fin b) := univ.filter fun j : Fin b => close i.val j.val

theorem edge_count (b : ℕ) : (endBad b).card ≤ 11 := by
  let f : Fin b → Fin 11 := fun j =>
    if h : j.val<2 then ⟨j.val,by omega⟩
    else ⟨min 10 (b+1-j.val),by omega⟩
  suffices (endBad b).card≤(univ (α:=Fin 11)).card by simpa using this
  refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
  intro i hi j hj eq
  have z := (mem_filter.mp hi).2
  have w := (mem_filter.mp hj).2
  have t := congrArg Fin.val eq
  apply Fin.ext
  simp only [f] at t
  split at t <;> split at t <;> simp only at t <;> omega

theorem near_count (i : Fin b) : (neighbors i).card ≤ 3 := by
  let f : Fin b → Fin 3 := fun j => ⟨min 2 (j.val+1-i.val),by omega⟩
  suffices (neighbors i).card≤(univ (α:=Fin 3)).card by simpa using this
  refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
  intro x hx y hy eq
  have z := (mem_filter.mp hx).2
  have w := (mem_filter.mp hy).2
  unfold close at z w
  have t := congrArg Fin.val eq
  apply Fin.ext
  simp only [f] at t
  omega

def bad (i : Index) (A : Blocks b → Finset (Fin b)) :=
  univ.filter fun v : Blocks b => v i ∈ A v

theorem bad_card (i : Index) (A : Blocks b → Finset (Fin b)) {c : ℕ}
    (h : ∀ v, (A v).card ≤ c)
    (g : ∀ v t, A (Function.update v i t)=A v) :
    (bad i A).card*b ≤ c*b^14 := by
  let f : Blocks b × Fin b → Sigma (fun _ : Blocks b => Fin b) :=
    fun p => ⟨Function.update p.1 i p.2,p.1 i⟩
  let S := bad i A ×ˢ univ (α:=Fin b)
  let T := univ.sigma A
  have bound : S.card ≤ T.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨x,d⟩ p
      refine mem_sigma.mpr ⟨mem_univ _,?_⟩
      simpa only [f,g] using (mem_filter.mp (mem_product.mp p).1).2
    intro x _ y _ eq
    let q : Sigma (fun _ : Blocks b => Fin b) → Blocks b × Fin b :=
      fun p => (Function.update p.1 i p.2,p.1 i)
    have ret (p : Blocks b × Fin b) : q (f p)=p := by simp [f,q]
    exact (ret x).symm.trans ((congrArg q eq).trans (ret y))
  simp only [S,T,card_product,card_sigma,card_univ,Fintype.card_fin] at bound
  refine bound.trans (le_trans (sum_le_sum (fun p _ => h p)) ?_)
  simp [Blocks,Index,Nat.mul_comm]

def endLoss (b : ℕ) (i : Index) := bad i (fun _ => endBad b)
def gapLoss (b : ℕ) (ij : Index × Index) := bad ij.2 (fun v : Blocks b => neighbors (v ij.1))
def sites (b : ℕ) := univ \ (univ.biUnion (endLoss b) ∪ pairs.biUnion (gapLoss b))

theorem block_supply (b : ℕ) : b*b^14 ≤ b*(sites b).card+427*b^14 := by
  let D := univ.biUnion (endLoss b)
  let E := pairs.biUnion (gapLoss b)
  have e : (sites b).card+(D∪E).card=b^14 := by
    rw [sites,card_sdiff_add_card_eq_card (subset_univ (D∪E))]
    simp [Blocks,Index]
  have d : D.card*b ≤ 154*b^14 := by
    calc
      _ ≤ (∑ i : Index, (endLoss b i).card)*b := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i : Index, (endLoss b i).card*b := sum_mul _ _ _
      _ ≤ ∑ _i : Index, 11*b^14 := sum_le_sum (fun _ _ =>
        bad_card _ _ (fun _ => edge_count b) (fun _ _ => rfl))
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul];ring
  have f : E.card*b ≤ 273*b^14 := by
    calc
      _ ≤ (∑ y ∈ pairs, (gapLoss b y).card)*b := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ y ∈ pairs, (gapLoss b y).card*b := sum_mul _ _ _
      _ ≤ ∑ _y ∈ pairs, 3*b^14 := by
        refine sum_le_sum fun y hy => bad_card y.2 _ (fun _ => near_count _) ?_
        intro v t
        simp [(mem_filter.mp hy).2.ne]
      _ = _ := by rw [sum_const,pair_count,smul_eq_mul];ring
  have w := Nat.mul_le_mul_right b (card_union_le D E)
  have q := congrArg (· * b) e
  rw [Nat.add_mul] at w q
  rw [Nat.mul_comm b,Nat.mul_comm b]
  omega

theorem room {v : Blocks b} (h : v ∈ sites b) (i : Index) :
    2≤(v i).val ∧ (v i).val+10≤b := by
  by_contra e
  apply (mem_sdiff.mp h).2
  exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨i,mem_univ _,
    mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩))

theorem far {v : Blocks b} (h : v ∈ sites b) {i j : Index} (ne : i≠j) :
    ¬close (v i).val (v j).val := by
  have g (x y : Index) (l : x<y) : ¬close (v x).val (v y).val := by
    intro c
    apply (mem_sdiff.mp h).2
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,l⟩,
      mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,c⟩⟩⟩))
  rcases lt_or_gt_of_ne ne with l|l
  · exact g i j l
  exact fun d => g j i l d.symm

end
end Barrier.Lap

