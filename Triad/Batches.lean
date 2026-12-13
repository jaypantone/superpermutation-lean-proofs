import Triad.Dye

/-! Enough qualified pairs in each block. Disjoint chunks permit a union bound
over witnesses, with no independence needed between the blocks. -/
namespace Triad
noncomputable section
open Classical Finset
variable {α : Type*} [Fintype α] {s M t L : ℕ}

def Block.code (b : Block s) : Fin s × Tag s := (b.level,b.name)
instance : Fintype (Block s) :=
  Fintype.ofInjective Block.code (by
    rintro ⟨a,u,x⟩ ⟨b,v,y⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl)

theorem blocks_le (s : ℕ) : Fintype.card (Block s) ≤ s * 3^s := by
  have e : Function.Injective (Block.code (s := s)) := by
    rintro ⟨a,u,x⟩ ⟨b,v,y⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  simpa [Tag,Color] using Fintype.card_le_of_injective _ e

/-- Any t disjoint chunks, each of length L, will do. -/
structure Batches (t L M : ℕ) where
  take : Fin t → Finset (Fin M)
  count : ∀ j, (take j).card = L
  apart : ∀ j k i, i ∈ take j → i ∈ take k → j = k

theorem Batches.enough (B : Batches t L M) (q : Board.ListOfSites s M)
    (h : ∀ b j, ∃ i ∈ B.take j, i ∈ q b) : Board.Ample t q := by
  intro b
  choose which e p using h b
  have v : Function.Injective which := fun j k f =>
    B.apart j k _ (e j) (f.symm ▸ e k)
  simpa only [card_univ,Fintype.card_fin] using
    (card_le_card_of_injOn which (s := univ) (t := q b) (fun j _ => p j) v.injOn)

theorem Batches.exists_of_le (h : t * L ≤ M) : Nonempty (Batches t L M) := by
  let g (j : Fin t) (i : Fin L) : Fin M :=
    ⟨j.val * L + i.val,lt_of_lt_of_le
      (calc
        _ < j.val * L + L := Nat.add_lt_add_left i.isLt _
        _ = (j.val+1) * L := (Nat.succ_mul _ _).symm
        _ ≤ t * L := Nat.mul_le_mul_right _ j.isLt) h⟩
  have inj (j : Fin t) : Function.Injective (g j) :=
    fun _ _ u => Fin.ext (Nat.add_left_cancel (congrArg Fin.val u))
  refine ⟨⟨fun j => univ.image (g j),fun j => by simp [card_image_of_injective _ (inj j)],?_⟩⟩
  intro j k i hj hk
  obtain ⟨u,_,rfl⟩ := mem_image.mp hj
  obtain ⟨v,_,e⟩ := mem_image.mp hk
  have eq : k.val * L + v.val = j.val * L + u.val := congrArg Fin.val e
  rcases lt_trichotomy j.val k.val with lt|lt|lt
  · have ha := Nat.mul_le_mul_right L (show j.val + 1 ≤ k.val from lt)
    rw [Nat.succ_mul] at ha
    omega
  · exact Fin.ext lt
  · have ha := Nat.mul_le_mul_right L (show k.val + 1 ≤ j.val from lt)
    rw [Nat.succ_mul] at ha
    omega

end
end Triad

