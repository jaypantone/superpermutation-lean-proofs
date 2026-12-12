import Arrow.Clock

variable [Wave.Plan]

namespace Arrow
open Finset Round4.PeriodicRepair PositiveParking Radius
variable {M r : ℕ} [NeZero M]

theorem launch {flags : Finset (ZMod M × Flag)} (test : Light flags r)
    (big : Wave.floor≤r) (room : horizon r < M) (div : r ∣ M)
    (a : Pace r M) (u : ℕ) :
    ∃ p : Clock r M, Follows a u p ∧ Avoids flags p := by
  let z := fun i => ((period*u+a.start i+2*(i*delays):ℕ):ZMod r)
  choose S L size gap wide cover using
    (fun i => hazards test big room (a.start i) (z i))
  obtain ⟨p,limit,wrap,legal⟩ := a.offsets S size
  obtain ⟨c,ok,motion⟩ := a.clockwork p L u limit wrap div (fun i => ⟨gap i,wide i⟩)
  refine ⟨c,ok,?_⟩
  intro t ht f flagged h active bad
  obtain ⟨i,hi,lo,up⟩ := a.inside t ht
  have w := (a.span i).2
  rw [motion i hi _ lo up.le,motion i hi _ (by omega) up] at active
  let δ := t-a.start i
  have time : δ≤2*width r := by unfold δ; omega
  have exacttime : a.start i+δ=t := by unfold δ; omega
  have safe := legal i hi
  have l := limit i
  have l' := limit (i+1)
  have piece : ∃ e : ℕ, e≤4*delays+3 ∧
      h=period*u+a.start i+2*(i*delays)+δ+e ∧
      (δ<L i → e/2=p i) ∧ (L i+2*delays≤δ → e/2=delays+p (i+1)) := by
    unfold Pace.motion at active
    refine ⟨h-(period*u+a.start i+2*(i*delays)+δ),?_⟩
    omega
  obtain ⟨e,he,eq,front,back⟩ := piece
  have collision : Hit flags (a.start i) (z i) δ e := by
    refine ⟨f,?_,?_⟩
    · rw [← Nat.cast_add,exacttime]; exact flagged
    · rw [bad,eq]; unfold z; simp only [Nat.cast_add,add_assoc]
  obtain ⟨member,quiet⟩ := cover i δ e time he collision
  rcases quiet with b | b
  · rw [front b] at member; exact safe.1 member
  · rw [back b] at member; exact safe.2 member

theorem family {flags : Finset (ZMod M × Flag)} (test : Light flags r)
    (big : Wave.floor≤r) (deep : 2^120*r^3≤M) (div : r ∣ M) :
    ∃ (a : Pace r M) (p : ℕ → Clock r M), ∀ u, Follows a u (p u) ∧ Avoids flags (p u) := by
  have hr := Wave.giant big
  have rp : 0<r := by omega
  have more : r≤r^3 := by simpa using Nat.pow_le_pow_right rp (show 1≤3 by decide)
  have space : r*width r≤M := by
    have st : width r≤r := by
      have h := Wave.size big
      dsimp [width,Wave.reach] at *
      omega
    have t := Nat.mul_le_mul_left r st
    have t' := Nat.pow_le_pow_right rp (by decide : 2≤3)
    rw [sq] at t'
    omega
  have room : horizon r < M := by have := horizonSmall big; omega
  obtain ⟨a⟩ := Pace.build rp space
  choose p ok using (fun u => launch test big room div a u)
  exact ⟨a,p,ok⟩

end Arrow
