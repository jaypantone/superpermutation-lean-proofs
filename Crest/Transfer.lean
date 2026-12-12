import Crest.Stripes
import Mathlib.Data.Fintype.Perm

/-! Transfer rare events from labelled independent coordinates to a
dense catalogue. Keeping the dependent coordinate costs at most M here. -/
namespace Crest
open Finset Radius Round4.Catalogue
variable {d n M r : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def readout (q : Shape n M) (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod M :=
  (q (π i).succ).val

theorem readout_rank (q : Shape n M) (hq : StrictMono q) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ord (fun j => (readout q π j).val) i=(π i).val := by
  have inc : StrictMono (fun j : Fin n => (q j.succ).val) := by
    intro a b h; exact hq (Fin.succ_lt_succ_iff.mpr h)
  have eq (j : Fin n) : (readout q π j).val=(q (π j).succ).val :=
    ZMod.val_natCast_of_lt (q (π j).succ).isLt
  rw [←ord_index inc (π i)]
  simp only [ord,eq,card_filter]
  exact Equiv.sum_comp π (fun a => if (q a.succ).val<(q (π i).succ).val then (1:ℕ) else 0)

theorem readout_count (B : Finset (Shape n M))
    (order : ∀ q∈B, StrictMono q ∧ q 0=0)
    (E : Finset (Fin n → ZMod M)) (codes : ∀ q∈B, ∀ π, readout q π ∈ E) :
    B.card*n.factorial ≤ E.card := by
  classical
  let f (a : Shape n M × Equiv.Perm (Fin n)) := readout a.1 a.2
  let S := B ×ˢ (univ : Finset (Equiv.Perm (Fin n)))
  have inj : Set.InjOn f S := by
    rintro ⟨p,π⟩ ha ⟨q,σ⟩ hb he
    obtain ⟨hp,pa⟩ := order p (mem_product.mp ha).1
    obtain ⟨hq,qa⟩ := order q (mem_product.mp hb).1
    change readout p π = readout q σ at he
    have same : π=σ := by
      ext i
      rw [←readout_rank p hp π i,←readout_rank q hq σ i,he]
    subst σ
    have pq : p=q := by
      funext i; refine Fin.cases (pa.trans qa.symm) (fun j => ?_) i
      obtain ⟨l,rfl⟩ := π.surjective j
      apply Fin.ext
      simpa only [readout,ZMod.val_natCast_of_lt (p (π l).succ).isLt,
        ZMod.val_natCast_of_lt (q (π l).succ).isLt] using congrArg ZMod.val (congrFun he l)
    rw [pq]
  have sub : S.image f ⊆ E := by
    intro x hx
    obtain ⟨⟨q,π⟩,h,rfl⟩ := mem_image.mp hx
    exact codes q (mem_product.mp h).1 π
  have z := card_le_card sub
  rw [card_image_of_injOn inj,show S.card=B.card*n.factorial by
    simp [S,Fintype.card_perm]] at z
  exact z

theorem transfer (big : 4096≤r) (short : M≤r^4)
    (A : Finset (Shape (d+1) M)) (order : ∀ q∈A, StrictMono q ∧ q 0=0)
    (full : M^d ≤ 112 * (d+1).factorial * A.card) {B : Finset (Shape (d+1) M)}
    (sub : B⊆A)
    (E : Finset (Fin (d+1) → ZMod M)) (codes : ∀ q∈B, ∀ π, readout q π ∈ E)
    (rare : r^32*E.card ≤ 4*M*M^(d+1)) :
    r^20 * B.card ≤ A.card := by
  have rp : 0<r := by omega
  have cc := readout_count B (fun q h => order q (sub h)) E codes
  have lim : (4*112)*M^2 ≤ r^12 := by
    calc
      _ ≤ r^4*(r^4)^2 := by
        apply Nat.mul_le_mul _ (Nat.pow_le_pow_left short _)
        exact (by omega : 4*112≤r).trans (by simpa using Nat.pow_le_pow_right rp (by decide : 1≤4))
      _ = _ := by ring
  apply (Nat.mul_le_mul_left_iff (by positivity : 0<r^12*(d+1).factorial)).mp
  calc
    _ = r^32*(B.card*(d+1).factorial) := by ring
    _ ≤ r^32*E.card := Nat.mul_le_mul_left _ cc
    _ ≤ _ := rare
    _ = 4*M^2*M^d := by ring
    _ ≤ 4*M^2*(112*(d+1).factorial*A.card) := Nat.mul_le_mul_left _ full
    _ = (4*112)*M^2*((d+1).factorial*A.card) := by ring
    _ ≤ r^12*((d+1).factorial*A.card) := Nat.mul_le_mul_right _ lim
    _ = _ := by ring

theorem few_steady_failures (big : 4096≤r) (dr : d+3=r) (short : M≤r^4)
    (A : Finset (Shape (d+1) M)) (order : ∀ q∈A, StrictMono q ∧ q 0=0)
    (full : M^d ≤ 112 * (d+1).factorial * A.card)
    (y : SitesDraw (d+2) M) :
    r^20 * (A.filter fun q => ¬Steady r q (positions y)).card ≤ A.card := by
  classical
  let V := Fin (d+1) → ZMod M
  let B (t : ZMod M) := (univ : Finset V).filter fun x =>
    (reach r:ℤ) ≤ |∑ i, sample (positions y) t (x i)|
  apply transfer big short A order full (filter_subset ..) (univ.biUnion B)
  · intro q hq π
    have no := (mem_filter.mp hq).2
    unfold Steady at no; push Not at no
    obtain ⟨t,ht⟩ := no
    refine mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    unfold readout
    rwa [Equiv.sum_comp π (fun i => sample (positions y) t (↑(q i.succ).val))]
  · calc
      _ ≤ r^32*∑ t, (B t).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ t, r^32*(B t).card := mul_sum .. 
      _ ≤ ∑ _t : ZMod M, 2*M^(d+1) := sum_le_sum fun t _ =>
        sample_price r (by omega) _ (by omega) _ (positions_inj y) t
      _ = 2*M*M^(d+1) := by rw [sum_const,card_univ,ZMod.card,smul_eq_mul]; ring
      _ ≤ _ := by gcongr; decide

end Crest
