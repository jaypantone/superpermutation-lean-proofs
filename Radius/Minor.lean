import Radius.Encoded
import Wave.Plan

variable [Wave.Plan]

namespace Radius
open Finset Round4.Catalogue Round4.GuardPatterns Round4.GuardSampling Round4.AffineBlocks
open Round4.ModularMinor Matrix
variable {S : Type} [Fintype S] [DecidableEq S] {d n M m r : ℕ} [NeZero M]
attribute [local instance 10] Classical.propDecidable

def rankGate (r : ℕ) (q : Shape (d+1) M) (t : ZMod M) (names : Fin (d+2) ↪ S)
    (w : S ↪ Sites M) (c : Choice (Fin (d+2))) (j : Fin (d+2)) : Prop :=
  let a := timeCoeff (d+2) c
  ∃ δ : ℤ, |δ| ≤ ((2^60*r:ℕ):ℤ) ∧
    referenceOffset q t j (fun u => site w (names u)) c + (a:ZMod M)*δ ∈ signedBox M (nativeRadius d a)

def radius (d r n : ℕ) (a : ℤ) :=
  nativeRadius d a+a.natAbs*(2^60*r)+2*(d+2)*(n+1)

private theorem norm_cost {c : Choice (Fin (d+2))} {a : ℕ} (dr : d+3=r) (dn : n≤Wave.depth) (cap : a≤Wave.depth*r) :
    2*(radius d r n (timeCoeff (d+2) c)+a+1)+1≤side r (32*Wave.U*r) c := by
  have du := Wave.dep
  have su : 2^60 ≤ Wave.U := (by decide : 2^60 ≤ 2^192).trans Wave.ud
  have price := Nat.mul_le_mul_left (2*(d+2)) (show n+1≤Wave.U+1 by omega)
  have ax := cap.trans (Nat.mul_le_mul_right r du)
  have t := Nat.mul_le_mul_right r su
  have tx := Nat.mul_le_mul_left r t
  dsimp [radius,nativeRadius,timeCoeff,side]
  by_cases mark : c.mark=none
  · simp only [ite_eq_left mark,show (1-((d:ℤ)+2)).natAbs=d+1 by omega]
    subst r; nlinarith only [ax,t,tx,price,su,Nat.zero_le d]
  · simp only [ite_eq_right mark,Int.natAbs_one,one_mul]; subst r; nlinarith only [ax,t,price,su,Nat.zero_le d]

private theorem transformed_gate (r : ℕ) (q : Shape (d+1) M) (t : ZMod M) (names : Fin (d+2) ↪ S)
    (col : Fin n → Fin (d+2)) (w : S ↪ Sites M) (c : Choice (Fin (d+2))) (j : Fin (d+2))
    (hit : rankGate r q t names w c j) :
    (∑ s, (globalEntry names (d+2) c s:ZMod M)*translated q t names col w s)+
      (timeCoeff (d+2) c:ZMod M)*(((q j).val:ZMod M)+t) ∈
      signedBox M (radius d r n (timeCoeff (d+2) c)) := by
  obtain ⟨δ,span,hit⟩ := hit
  obtain ⟨e,small,gate⟩ := translated_sum q t names col w c j
  rw [gate] at hit
  obtain ⟨u,hu,eq⟩ := mem_image.mp hit
  let a := timeCoeff (d+2) c
  suffices z : (∑ s, (globalEntry names (d+2) c s:ZMod M)*translated q t names col w s)+
      (timeCoeff (d+2) c:ZMod M)*(((q j).val:ZMod M)+t) = ((u-a*δ-e:ℤ):ZMod M) by
    rw [z]
    apply mem_signedBox
    have b := abs_le.mpr (mem_Icc.mp hu)
    have le : |a*δ| ≤ |a| * ((2^60*r:ℕ):ℤ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left span (abs_nonneg _)
    have ab := (abs_sub (u-a*δ) e).trans (add_le_add ((abs_sub ..).trans (add_le_add b le)) small)
    dsimp only [radius,a] at *
    push_cast at *
    exact ab
  dsimp [a]; push_cast; linear_combination -eq

set_option maxHeartbeats 1500000 in
theorem minor_loss (q : Shape (d+1) M) (t : ZMod M) (names : Fin (d+2) ↪ S)
    (stage : M=m+Fintype.card S) (mp : 0<m) (dr : d+3=r) (dn : n≤Wave.depth) (slot : Fin (Wave.reach) → Fin (d+2)) :
    let live (w : S ↪ Sites M) := univ.filter (fun c => ∃ l, rankGate r q t names w c (slot l))
    let bad := univ.filter (fun w => n^2<(live w).card)
    m^n*bad.card ≤ (16*r^2*Wave.reach*(32*Wave.U*r))^n*Fintype.card (S ↪ Sites M) := by
  classical
  intro live bad
  let k := d+2
  have hk : 2≤k := by dsimp [k]; omega
  have kr : k≤r := by dsimp [k]; omega
  have cardJ : Fintype.card (Fin (d+2))≤r := by simp; omega
  let tup := Fin n → Choice (Fin (d+2)) × Fin (Wave.reach)
  let Ω := S ↪ Sites M
  let event (p : tup) := (univ : Finset Ω).filter fun w => ∀ i, rankGate r q t names w (p i).1 (slot (p i).2)
  let qual := (univ : Finset tup).filter (fun p => ∃ col : Fin n → Fin (d+2),
    (Matrix.of fun i j => entry k (p i).1 (col j)).det≠0)
  have cover : bad ⊆ qual.biUnion event := by
    intro w hw
    have big : n^2<(live w).card := (mem_filter.mp hw).2
    obtain ⟨rows,col,mem,det⟩ := many_rows hk (live w) (n := n) (by simpa using big)
    have hit i : ∃ l, rankGate r q t names w (rows i) (slot l) := (mem_filter.mp (mem i)).2
    choose l good using hit
    exact mem_biUnion.mpr ⟨fun i => (rows i,l i),mem_filter.mpr ⟨mem_univ _,col,det⟩,mem_filter.mpr ⟨mem_univ _,good⟩⟩
  have each (p : tup) (hp : p∈qual) : m^n*(event p).card ≤ (∏ i, side r (32*Wave.U*r) (p i).1)*Fintype.card Ω := by
    obtain ⟨col,det⟩ := (mem_filter.mp hp).2
    let A : Matrix (Fin n) S ℤ := Matrix.of fun i s => globalEntry names k (p i).1 s
    let C : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => A i (names (col j))
    have entries i j : C i j=entry k (p i).1 (col j) := at_name names _ _
    have nonsing : C.det≠0 := by
      have equal : C=Matrix.of (fun i j => entry k (p i).1 (col j)) := Matrix.ext entries
      rwa [equal]
    let radi i := radius d r n (timeCoeff k (p i).1)
    let off i := (timeCoeff k (p i).1:ZMod M)*(((q (slot (p i).2)).val:ZMod M)+t)
    let Z := translated q t names col
    have lim := changed_minor_loss stage mp A (fun j => names (col j)) off radi nonsing Z
      (translated_fixed q t names col) (translated_recover q t names col)
    have cost (i) : 2*(radi i+rowNorm C i+1)+1≤side r (32*Wave.U*r) (p i).1 := by
      have norm : rowNorm C i≤Wave.depth*r := by
        unfold rowNorm
        calc
          _ ≤ ∑ _j : Fin n, r := sum_le_sum (fun j _ => by rw [entries]; exact (entry_small _ _ k hk).trans kr)
          _ = n*r := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ dn
      exact norm_cost dr dn norm
    let actual := (univ : Finset Ω).filter fun w => ∀ i,
      (∑ s, (A i s:ZMod M)*Z w s)+off i ∈ signedBox M (radi i)
    have inc : event p ⊆ actual := by
      intro w hw
      have yes : ∀ i, rankGate r q t names w (p i).1 (slot (p i).2) := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _,fun i => transformed_gate r q t names col w _ _ (yes i)⟩
    have bound : m^n*actual.card ≤ (∏ i, (2*(radi i+rowNorm C i+1)+1))*Fintype.card Ω := by
      convert lim using 2
    calc
      _ ≤ m^n*actual.card := Nat.mul_le_mul_left _ (card_le_card inc)
      _ ≤ _ := bound
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.prod_le_prod (fun i _ => cost i))
  have counts := (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ m^n*(∑ p∈qual, (event p).card) := Nat.mul_le_mul_left _ counts
    _ ≤ ∑ p∈qual, ((∏ i, side r (32*Wave.U*r) (p i).1)*Fintype.card Ω) := by rw [mul_sum]; exact sum_le_sum each
    _ ≤ ∑ p : tup, ((∏ i, side r (32*Wave.U*r) (p i).1)*Fintype.card Ω) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = (∑ p : Choice (Fin (d+2)) × Fin (Wave.reach), side r (32*Wave.U*r) p.1)^n*Fintype.card Ω := by
      rw [← sum_mul,← Fintype.prod_sum (fun (_ : Fin n) (p : Choice (Fin (d+2)) × Fin (Wave.reach)) => side r (32*Wave.U*r) p.1)]; simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by simpa only [Fintype.card_fin] using total_sides_cost (L:=Fin (Wave.reach)) (B:=32*Wave.U*r) cardJ) _)

end Radius
