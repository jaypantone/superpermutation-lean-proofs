import Round4.CrowdedTimes
import Round4.SingleTimeLists
import Round4.SixteenBlocks

namespace Round4.AffineBlocks
open Finset Round4.Catalogue Round4.GuardPatterns Round4.GuardSampling Round4.RendererRanks
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {Θ V : Type} [Fintype Θ] [DecidableEq V]
variable {M m d r h J : Nat} [NeZero M]
attribute [local instance 10] Classical.propDecidable

/-- A list of at most 8r raw candidates costs at most one draw in r.
Only the one-shape catalogue marginal is used. -/
theorem catalogue_list_cost (cat : Θ → Finset V) (A : Finset V) (rp : 0<r) (few : A.card≤8*r)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ) :
    r*(univ.filter (fun θ => ∃ v∈A, v∈cat θ)).card≤Fintype.card Θ := by
  classical
  let E (v) := univ.filter (fun θ => v∈cat θ)
  have sub : univ.filter (fun θ => ∃ v∈A, v∈cat θ)⊆A.biUnion E := by
    intro θ h; obtain ⟨v,hv,ok⟩ := (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  have bound := (card_le_card sub).trans card_biUnion_le
  apply (Nat.mul_le_mul_left_iff (by positivity : 0<8*r)).mp
  calc
    _ = (8*r^2)*(univ.filter (fun θ => ∃ v∈A, v∈cat θ)).card := by ring
    _ ≤ (72*r^2)*∑ v∈A, (E v).card := Nat.mul_le_mul (by omega) bound
    _ ≤ ∑ _v∈A, Fintype.card Θ := by rw [mul_sum]; exact sum_le_sum (fun v _ => marg v)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (Fintype.card Θ) few

private theorem weighted_count {A : Type} [DecidableEq A] (E crowd : Finset A)
    (value : A → Nat) (r m N D : Nat) (rp : 0<r) (atMost : ∀ w, value w≤D)
    (eligible : m*E.card≤512*r*N) (crowdBound : m*crowd.card≤N)
    (outside : ∀ w∈E\crowd, r*value w≤D) :
    m*∑ w∈E, value w≤513*N*D := by
  have good : m*∑ w∈E\crowd, value w≤512*N*D := by
    apply (Nat.mul_le_mul_left_iff rp).mp
    calc
      _ = m*(∑ w∈E\crowd, r*value w) := by rw [← mul_sum]; ring
      _ ≤ m*∑ _w∈E\crowd, D := Nat.mul_le_mul_left _ (sum_le_sum outside)
      _ ≤ (m*E.card)*D := by rw [sum_const,nsmul_eq_mul,← mul_assoc]; gcongr; exact card_le_card sdiff_subset
      _ ≤ (512*r*N)*D := Nat.mul_le_mul_right _ eligible
      _ = _ := by ring
  have bad : m*∑ w∈E∩crowd, value w≤N*D := calc
    _ ≤ m*∑ _w∈E∩crowd, D := Nat.mul_le_mul_left _ (sum_le_sum (fun w _ => atMost w))
    _ ≤ (m*crowd.card)*D := by rw [sum_const,nsmul_eq_mul,← mul_assoc]; gcongr; exact card_le_card inter_subset_right
    _ ≤ _ := Nat.mul_le_mul_right _ crowdBound
  rw [← sum_inter_add_sum_sdiff E crowd (fun w => value w),Nat.mul_add]; nlinarith only [good,bad]

private theorem uncast_counts (m e r total : Nat)
    (h : (m:ℝ)*e≤2*(256:Nat)*(r:ℝ)*total) : m*e≤512*r*total := by exact_mod_cast h

set_option maxHeartbeats 600000 in
/-- One fixed time, neighbour, shared slot, and foreign mobile. The sum
counts all compatible foreign draws on the same named background law. -/
theorem filtered_time_budget {x : Fin (d+3) ↪ K} {a : Line K} (s : SampleScale r M d h J)
    (st : M=m+Fintype.card (Guards x a)) (mp : 0<m) (room : (d+2)^4≤m)
    (wide : (r:ℝ)*(4*r+2*0+Fintype.card (Guards x a)+2)/M≤0.25)
    (q : Shape (d+1) M) (rawQ : RawGeometry r h q) (t : ZMod M)
    (b : Neighbour x a) (j u : Fin (d+2))
    (stock : Finset (Shape (d+1) M)) (cat : Θ → Finset (Shape (d+1) M))
    (subset : ∀ θ, cat θ⊆stock) (geom : ∀ v∈stock, GapShape (h-1) v)
    (gp : 0<h-1) (size : 2*(d+2)<M)
    (marg : ∀ v, 72*r^2*(univ.filter (fun θ => v∈cat θ)).card≤Fintype.card Θ) :
    let Ω := Guards x a ↪ Sites M
    let y (w : Ω) := fun l => site w (privateGuards b l)
    let E := (univ : Finset Ω).filter (fun w => possibleMobile q t b j u h r 0 w)
    let draws (w : Ω) := univ.filter (fun θ => ∃ v∈cat θ, SingleTime q t j u (y w) v)
    m*(∑ w∈E, (draws w).card)≤513*Fintype.card Ω*Fintype.card Θ := by
  classical
  intro Ω y E draws
  let crowd := (univ : Finset Ω).filter fun w =>
    1<(univ.filter (fun l => ∃ x∈univ.image (y w), (((q l).val:ZMod M)+t).val=x.val)).card
  have loss := crowded_loss (privateGuards b) q rawQ t st mp
  change m^2*crowd.card≤_ at loss
  have crowdBound : m*crowd.card≤Fintype.card Ω := by
    apply (Nat.mul_le_mul_left_iff mp).mp
    calc
      _ = m^2*crowd.card := by ring
      _ ≤ _ := loss
      _ ≤ _ := Nat.mul_le_mul_right _ room
  have dr := s.labels
  have rp : 0<r := by have := s.roles; omega
  have few := (tester_costs s.labels s.roles).1 0 (by omega)
  have charge := mobile_probability s st mp (T := 0) (by simpa using wide) q t j u (by simp) (privateGuards b) univ
    (by simp; omega) univ (fun _ _ _ _ => mem_univ _) 256 few.1 few.2
  have eligible : m*E.card≤512*r*Fintype.card Ω := by
    apply uncast_counts
    apply le_trans _ (charge.trans_eq (by rw [card_univ]))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr; apply card_le_card
    intro w hw; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  have outside (w) (hw : w∈E\crowd) : r*(draws w).card≤Fintype.card Θ := by
    let A := stock.filter (SingleTime q t j u (y w))
    have sparse := (mem_sdiff.mp hw).2
    simp only [crowd,mem_filter,mem_univ,true_and,not_lt] at sparse
    have count : A.card≤8*r := (single_time_count q rawQ t j u (y w) stock geom gp size sparse).trans_eq (by rw [dr])
    apply le_trans _ (catalogue_list_cost cat A rp count marg)
    apply Nat.mul_le_mul_left; apply card_le_card; intro θ hh
    obtain ⟨v,hv,ok⟩ := (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨mem_univ _,v,mem_filter.mpr ⟨subset θ hv,ok⟩,hv⟩
  exact weighted_count E crowd (fun w => (draws w).card) r m _ _ rp (fun w => card_le_univ _)
    eligible crowdBound outside

end Round4.AffineBlocks

