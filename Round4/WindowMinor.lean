import Round4.GuardMinor
import Radius.Rows
import Round4.SharedStationary

namespace Round4.GuardPatterns
open Finset Round4.Catalogue Round4.GuardSampling Round4.ModularMinor Matrix
variable {J S L : Type} [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] [Fintype L]
variable {M m r k B T : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

private def pairEquiv : Choice J ≃ {p : J × Option J // p.2≠some p.1} where
  toFun c := ⟨(c.mobile,c.mark),c.apart⟩
  invFun p := ⟨p.val.1,p.val.2,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Choice J) := Fintype.ofEquiv _ pairEquiv.symm

def timeCoeff (k : Nat) (c : Choice J) : ℤ := if c.mark=none then 1-(k:ℤ) else 1

def side (r B : Nat) (c : Choice J) : Nat := if c.mark=none then 8*r*B else 8*B

theorem total_sides (cardJ : Fintype.card J≤r) (slots : Fintype.card L≤r) :
    ∑ p : Choice J × L, side r B p.1 ≤ 16*r^3*B := by
  classical
  let all (p : J × Option J) := if p.2=none then 8*r*B else 8*B
  have lim : (∑ c : Choice J, side r B c) ≤ ∑ p : J × Option J, all p := by
    let f (c : Choice J) := (c.mobile,c.mark)
    have fi : Function.Injective f := fun a b h => pairEquiv.injective (Subtype.ext h)
    rw [show (∑ c : Choice J, side r B c) = ∑ p∈univ.image f, all p by rw [sum_image (fun _ _ _ _ eq => fi eq)]; rfl]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have sum : (∑ p : J × Option J, all p)=Fintype.card J*(8*r*B+Fintype.card J*(8*B)) := by
    simp [Fintype.sum_prod_type,Fintype.sum_option,all]
  rw [sum] at lim
  rw [Fintype.sum_prod_type_right]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  calc
    _ ≤ r*(r*(8*r*B+r*(8*B))) := Nat.mul_le_mul slots (lim.trans (by gcongr))
    _ = _ := by ring

theorem total_sides_cost (cardJ : Fintype.card J≤r) :
    ∑ p : Choice J × L, side r B p.1 ≤ 16*r^2*Fintype.card L*B := by
  classical
  let all (p : J × Option J) := if p.2=none then 8*r*B else 8*B
  have lim : (∑ c : Choice J, side r B c) ≤ ∑ p : J × Option J, all p := by
    let f (c : Choice J) := (c.mobile,c.mark)
    have fi : Function.Injective f := fun a b h => pairEquiv.injective (Subtype.ext h)
    rw [show (∑ c : Choice J, side r B c) = ∑ p∈univ.image f, all p by rw [sum_image (fun _ _ _ _ eq => fi eq)]; rfl]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have sum : (∑ p : J × Option J, all p)=Fintype.card J*(8*r*B+Fintype.card J*(8*B)) := by
    simp [Fintype.sum_prod_type,Fintype.sum_option,all]
  rw [sum] at lim
  rw [Fintype.sum_prod_type_right]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  calc
    _ ≤ Fintype.card L*(r*(8*r*B+r*(8*B))) := Nat.mul_le_mul le_rfl (lim.trans (by gcongr))
    _ = _ := by ring

def globalEntry (names : J ↪ S) (k : Nat) (c : Choice J) (s : S) : ℤ :=
  ∑ j, if names j=s then entry k c j else 0

omit [Fintype S] in
theorem at_name (names : J ↪ S) (c : Choice J) (j : J) :
    globalEntry names k c (names j)=entry k c j := by simp [globalEntry,names.injective.eq_iff]

omit [Fintype J] in
theorem entry_small (c : Choice J) (i : J) (k : Nat) (hk : 2≤k) : (entry k c i).natAbs≤k := by
  have non := c.apart
  unfold entry
  split_ifs <;> simp_all <;> omega

/-- At one window start a choice includes the actual current slot. Its
offset can depend on that slot and choice, and is fixed before the draw. -/
def windowGate (names : J ↪ S) (off : Choice J × L → ZMod M) (k B T : Nat)
    (w : S ↪ Sites M) (c : Choice J) (l : L) : Prop :=
  (∑ s, (globalEntry names k c s:ZMod M)*(w s).val)+off (c,l) ∈
    signedBox M (B+(timeCoeff k c).natAbs*T)

set_option maxHeartbeats 1200000 in
/-- Over 256 distinct mobile/mark choices at one window of one block.
Slots can vary from witness to witness with no extra minor-selection factor. -/
theorem window_loss (names : J ↪ S) (off : Choice J × L → ZMod M)
    (stage : M=m+Fintype.card S) (mp : 0<m) (cardJ : Fintype.card J≤r)
    (slots : Fintype.card L≤r) (hk : 2≤k) (kr : k≤r)
    (span : T≤B) (wide : 32*r+3≤2*B) :
    let live (w : S ↪ Sites M) := univ.filter (fun c => ∃ l, windowGate names off k B T w c l)
    let bad := univ.filter (fun w => 256<(live w).card)
    m^16*bad.card ≤ (16*r^3*B)^16*Fintype.card (S ↪ Sites M) := by
  classical
  intro live bad
  let tup := Fin 16 → Choice J × L
  let Ω := S ↪ Sites M
  let event (p : tup) := (univ : Finset Ω).filter fun w => ∀ i, windowGate names off k B T w (p i).1 (p i).2
  let qual := (univ : Finset tup).filter (fun p => ∃ col : Fin 16 → J,
    (Matrix.of fun i j => entry k (p i).1 (col j)).det≠0)
  have cover : bad ⊆ qual.biUnion event := by
    intro w hw
    have big : 256<(live w).card := (mem_filter.mp hw).2
    obtain ⟨rows,col,mem,det⟩ := many_rows hk (live w) (n := 16) (by simpa using big)
    have hit i : ∃ l, windowGate names off k B T w (rows i) l := (mem_filter.mp (mem i)).2
    choose l good using hit
    exact mem_biUnion.mpr ⟨fun i => (rows i,l i),mem_filter.mpr ⟨mem_univ _,col,det⟩,mem_filter.mpr ⟨mem_univ _,good⟩⟩
  have each (p : tup) (hp : p∈qual) : m^16*(event p).card ≤ (∏ i, side r B (p i).1)*Fintype.card Ω := by
    obtain ⟨col,det⟩ := (mem_filter.mp hp).2
    let A : Matrix (Fin 16) S ℤ := Matrix.of fun i s => globalEntry names k (p i).1 s
    let C : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j => A i (names (col j))
    have entries i j : C i j=entry k (p i).1 (col j) := at_name names _ _
    have nonsing : C.det≠0 := by
      have equal : C=Matrix.of (fun i j => entry k (p i).1 (col j)) := Matrix.ext entries
      rwa [equal]
    let radi i := B+(timeCoeff k (p i).1).natAbs*T
    have lim := guard_minor_loss stage mp A (fun j => names (col j)) (fun i => off (p i)) radi nonsing
    have cost (i) : 2*(radi i+rowNorm C i+1)+1≤side r B (p i).1 := by
      have norm : rowNorm C i≤16*r := by
        unfold rowNorm
        calc
          _ ≤ ∑ _j : Fin 16, r := sum_le_sum (fun j _ => by rw [entries]; exact (entry_small _ _ k hk).trans kr)
          _ = _ := by simp
      dsimp [radi,side,timeCoeff]
      by_cases mark : (p i).1.mark=none
      · rw [ite_eq_left mark,ite_eq_left mark]
        have ac : (1-(k:ℤ)).natAbs≤r := by omega
        have products := Nat.mul_le_mul ac span
        nlinarith [Nat.mul_le_mul_right B (show 1≤r by omega)]
      · rw [ite_eq_right mark,ite_eq_right mark]
        simp only [Int.natAbs_one,one_mul]; omega
    let actual := (univ : Finset Ω).filter fun w => ∀ i,
      (∑ s, (A i s:ZMod M)*(w s).val)+off (p i) ∈ signedBox M (radi i)
    have inc : event p ⊆ actual := by
      intro w hw
      have yes : ∀ i, windowGate names off k B T w (p i).1 (p i).2 := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _,fun i => yes i⟩
    have bound : m^16*actual.card ≤ (∏ i, (2*(radi i+rowNorm C i+1)+1))*Fintype.card Ω := by
      convert lim using 2
    calc
      _ ≤ m^16*actual.card := Nat.mul_le_mul_left _ (card_le_card inc)
      _ ≤ _ := bound
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.prod_le_prod (fun i _ => cost i))
  have counts := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ m^16*(∑ p∈qual, (event p).card) := Nat.mul_le_mul_left _ counts
    _ ≤ ∑ p∈qual, ((∏ i, side r B (p i).1)*Fintype.card Ω) := by rw [mul_sum]; exact sum_le_sum each
    _ ≤ ∑ p : tup, ((∏ i, side r B (p i).1)*Fintype.card Ω) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = (∑ p : Choice J × L, side r B p.1)^16*Fintype.card Ω := by
      rw [← sum_mul,← Fintype.prod_sum (fun (_ : Fin 16) (p : Choice J × L) => side r B p.1)]; simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (total_sides cardJ slots) _)

end Round4.GuardPatterns
