import Round4.PaidWindows
import Round4.ChangedBatches
import Quantitative.CompiledEventAvoidance

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals CoefficientTwoPrecision.MacroCatalogue
open CoefficientTwoPrecision.RepairProgram CoefficientTwoPrecision.CompiledEventAvoidance
open PositiveParking

def linearFlags {M : Nat} (flags : Finset (ZMod M × Flag)) (cut : ZMod M) : TimedFlags :=
  flags.image fun e => ((e.1-cut).val, e.2)

def linearPads {M : Nat} (flags : Finset (ZMod M × Flag)) (L : Nat) (cut : ZMod M) :
    Finset Nat := (forbiddenCuts flags L).image fun t => (t-cut).val

/-- Cutting in a free gap makes each circular pad a whole integer interval. -/
private theorem cut_pad_funded {M L : Nat} [NeZero M] (flags : Finset (ZMod M × Flag))
    (cut : ZMod M) (e : ZMod M × Flag) (he : e ∈ flags)
    (left : L ≤ (e.1-cut).val) (right : (e.1-cut).val + L < M) :
    Finset.Icc ((e.1-cut).val-L) ((e.1-cut).val+L) ⊆ linearPads flags L cut := by
  intro x hx
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hx
  let d := x + L - (e.1-cut).val
  have hd : d ≤ 2*L := by dsimp [d]; omega
  have heq : e.1 - (L : ZMod M) + (d : ZMod M) - cut = (x : ZMod M) := by
    have ecast : (d : ZMod M) = (x : ZMod M) + L - (e.1-cut) := by
      dsimp [d]
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val]
    rw [ecast]; abel
  exact Finset.mem_image.mpr ⟨_, mem_forbiddenCuts flags L e he d hd,
    (congrArg ZMod.val heq).trans (ZMod.val_natCast_of_lt (by omega))⟩

/-- Build paid windows from labelled circular events. The two density
hypotheses are the outputs required from the collision counting proof:
a bound on the union of padded times and a cap on distinct pairs per
connected padded component. -/
theorem windows_of_circular_flags {M k H : Nat} [NeZero M] (period : H ∣ k+1)
    (space : 1 + 2*(k+1) ≤ M) (flags : Finset (ZMod M × Flag))
    (budget : 100*(k+1)*(forbiddenCuts flags (H+2)).card ≤ M)
    (roles : ∀ e ∈ flags, roleIndex e.2.1 ≤ k)
    (cap : ∀ (cut : ZMod M) (b : Band),
      b.first ∈ (linearFlags flags cut).image Prod.fst →
      b.last ∈ (linearFlags flags cut).image Prod.fst →
      b.pad (H+2) ⊆ linearPads flags (H+2) cut →
      2*(labelsIn (linearFlags flags cut) b).card < H) :
    ∃ cut : ZMod M, ∃ ws : List (Window k H),
      1 + totalWidth ws + 2*(k+1) ≤ M ∧ flagBudget ws ≤ (forbiddenCuts flags (H+2)).card ∧
      ∀ e ∈ flags, CoversFlag 1 ws (e.1-cut).val e.2 := by
  classical
  have hH : H ≤ k+1 := Nat.le_of_dvd (by omega) period
  obtain ⟨cut,hgap⟩ := common_cut (r := k+1) (by omega) flags budget
  let events := linearFlags flags cut
  let times := events.image Prod.fst
  let paid := linearPads flags (H+2) cut
  have ht (t : Nat) (h : t ∈ times) :
      ∃ e ∈ flags, (e.1-cut).val = t := by
    obtain ⟨f,hf,hft⟩ := Finset.mem_image.mp h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨e,he,hft⟩
  have hrange (t : Nat) (h : t ∈ times) : 4*(k+1)+4 < t ∧ t+(4*(k+1)+4) < M := by
    obtain ⟨e,he,rfl⟩ := ht t h
    exact hgap e he
  obtain ⟨bs,sep,members,covers⟩ := group_times (H+2) paid (times.sort (· ≤ ·))
    (times.pairwise_sort _) (fun t ht' => by
      obtain ⟨e,he,rfl⟩ := ht t ((Finset.mem_sort _).mp ht')
      obtain ⟨l,r⟩ := hgap e he
      exact cut_pad_funded flags cut e he (by omega) (by omega))
  simp only [Finset.mem_sort] at members covers
  obtain ⟨ws,width,cost,cover⟩ := windows_from_bands events bs 1 paid space sep
    (fun b hb => by have := (hrange _ (members b hb).1).1; omega)
    (fun b hb => by have := (hrange _ (members b hb).2.1).2; omega)
    (fun b hb => (members b hb).2.2)
    (fun b hb => cap cut b (members b hb).1 (members b hb).2.1 (members b hb).2.2)
    (fun f hf => by obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact roles e he)
  refine ⟨cut, ws, width, cost.trans Finset.card_image_le, ?_⟩
  intro e he
  let f : Nat × Flag := ((e.1-cut).val,e.2)
  have hf : f ∈ events := Finset.mem_image.mpr ⟨e,he,rfl⟩
  obtain ⟨b,hb,hcontains⟩ := covers f.1 (Finset.mem_image.mpr ⟨f,hf,rfl⟩)
  exact cover b hb f hf hcontains

/-- Recover the concrete segment of the macro list covering an absolute flag. -/
private theorem split_at_flag {k H : Nat} {ws : List (Window k H)} {middle : List Macro}
    {cost phase : Nat} (c : Compiled phase ws middle cost) (previous : List Macro)
    (hphase : normalCount previous = phase) (t : Nat) (f : Flag)
    (flagged : CoversFlag (batchCount previous) ws t f) :
    ∃ (pre : List Macro) (w : Window k H) (a : IntervalRepair) (rest : List Macro), previous ++ middle = pre ++ a.program ++ rest ∧
      ValidRepair (k := k) (H := H) w (normalCount pre) a ∧
      batchCount pre + w.first ≤ t ∧ t ≤ batchCount pre + w.last ∧ f ∈ w.bad := by
  induction c generalizing previous with
  | nil => exact False.elim flagged
  | @cons ph w ws a rest cost h tail ih =>
    rcases flagged with hf | ht
    · exact ⟨previous, w, a, rest, (List.append_assoc ..).symm, hphase.symm ▸ h, hf⟩
    · have hc := a.counts.1.trans h.fits
      rw [← hc, ← batchCount_append] at ht
      obtain ⟨pre,v,b,post,hs,hh⟩ := ih (previous ++ a.program)
        (by rw [normalCount_append,hphase]) ht
      exact ⟨pre,v,b,post,(List.append_assoc ..).symm.trans hs,hh⟩

/-- Check the actual target prefix in the whole program, including arbitrary
earlier repairs and the terminal correction. -/
theorem avoids_compiled_flag {k H : Nat} {ws : List (Window k H)} {middle : List Macro}
    {cost : Nat} (compiled : Compiled 1 ws middle cost) (trailer : List Macro)
    (t : Nat) (f : Flag) (flagged : CoversFlag 1 ws t f) (u within : Nat) (hw : within ≤ k) :
    let p := execute PositiveParking.star (repeatWord (H*u) (List.range k)) f.1
    let program := [Macro.normal] ++ middle ++ trailer
    execute PositiveParking.star ((programWord k program).take (t*k+within)) p ≠ some f.2 := by
  obtain ⟨pre,w,a,rest,hs,hv,h1,h2,hf⟩ := split_at_flag compiled [.normal] rfl t f flagged
  let localTime := t - batchCount pre
  have hl : w.first ≤ localTime := by dsimp [localTime]; omega
  have hr : localTime ≤ w.last := by dsimp [localTime]; omega
  have localSafe := safe_at_flag pre hv hl hr hw f hf u
  have htime : t*k+within = (programWord k pre).length + (localTime*k+within) := by
    rw [programWord_length, Nat.mul_comm k, ← Nat.add_assoc, ← Nat.add_mul]
    dsimp [localTime]; congr 2; omega
  have hlw : localTime*k+within ≤ (programWord k a.program).length := by
    rw [programWord_length, a.counts.1, hv.fits, Nat.mul_comm k]
    have room := w.rightRoom
    have hmul := Nat.mul_le_mul_right k (show localTime+1 ≤ w.width by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  dsimp only
  rw [hs]
  simp only [programWord, List.flatMap_append, List.append_assoc] at *
  rw [htime, List.take_length_add_append, List.take_append_of_le_length hlw]
  exact localSafe

end Round4.PeriodicRepair

namespace Round4.PeriodicRepair
open CoefficientTwoPrecision.RepairIntervals CoefficientTwoPrecision.MacroCatalogue
open PositiveParking

/-- The repair schedule shared by all subgroup offsets, with a bound on its
actual changed batches. The flag budget and component cap are hypotheses
about this one circle. -/
theorem circular_repair {M k H : Nat} [NeZero M] (period : H ∣ k+1) (aligned : k+1 ∣ M)
    (space : 1 + 2*(k+1) ≤ M) (flags : Finset (ZMod M × Flag))
    (budget : 100*(k+1)*(forbiddenCuts flags (H+2)).card ≤ M)
    (roles : ∀ e ∈ flags, roleIndex e.2.1 ≤ k)
    (cap : ∀ (cut : ZMod M) (b : Band),
      b.first ∈ (linearFlags flags cut).image Prod.fst →
      b.last ∈ (linearFlags flags cut).image Prod.fst →
      b.pad (H+2) ⊆ linearPads flags (H+2) cut →
      2*(labelsIn (linearFlags flags cut) b).card < H) :
    ∃ (cut : ZMod M) (p : List Macro), batchCount p = M ∧ k+1 ∣ normalCount p ∧
      (∃ ft, p = .normal :: ft) ∧ (∃ lp, p = lp ++ [.normal]) ∧ Macro.parking true ∉ p ∧
      changedBatches false p ≤ (forbiddenCuts flags (H+2)).card + 2*(k+1)+1 ∧
      ∀ e ∈ flags, ∀ u within : Nat, within ≤ k →
        execute PositiveParking.star ((programWord k p).take ((e.1-cut).val*k + within))
          (execute PositiveParking.star (repeatWord (H*u) (List.range k)) e.2.1) ≠ some e.2.2 := by
  obtain ⟨cut,ws,hroom,hbudget,hflags⟩ :=
    windows_of_circular_flags period space flags budget roles cap
  obtain ⟨m,c,e,n,comp,hc,he,hn,_,hbatch,hdiv,hfirst,hlast⟩ :=
    closed_repair_program period aligned ws hroom
  refine ⟨cut,_,hbatch,hdiv,hfirst,hlast,?_,?_,?_⟩
  · simp [compiled_parking_order comp]
  · have h := changed_in_closed comp e n (by omega)
    exact h.trans (by omega)
  · intro f hf u within hw
    simpa only [List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using
      avoids_compiled_flag comp (List.replicate e (.parking false) ++ List.replicate n .normal)
        _ _ (hflags f hf) u within hw

end Round4.PeriodicRepair
