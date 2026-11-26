import Round4.CircularSchedule

namespace Round4.PeriodicRepair
open Finset CoefficientTwoPrecision.RepairIntervals
variable {M T L D P : Nat} [NeZero M]

/-- In a window of T batches, all flags can be covered by at most P
labelled intervals of diameter D in coordinates from that window's start. -/
def WindowCover (flags : Finset (ZMod M × Flag)) (T D P : Nat) : Prop :=
  ∀ start : ZMod M, ∃ bands : Finset (Flag × Nat), bands.card≤P ∧
    ∀ e∈flags, (e.1-start).val≤T → ∃ b∈bands, e.2=b.1 ∧ b.2≤(e.1-start).val ∧ (e.1-start).val≤b.2+D

omit [NeZero M] in
/-- For each block/choice that occurs, take its earliest witnessed batch
in the chosen window. A uniform pairwise diameter and a common flag label
then give exactly one interval for that block/choice. -/
theorem cover_of_codes {C : Type} (flags : Finset (ZMod M × Flag))
    (available : ∀ start : ZMod M, ∃ (codes : Finset C) (sees : C → ZMod M × Flag → Prop),
      codes.card≤P ∧ (∀ e∈flags, (e.1-start).val≤T → ∃ c∈codes, sees c e) ∧
      ∀ c∈codes, ∀ e∈flags, (e.1-start).val≤T → sees c e →
        ∀ f∈flags, (f.1-start).val≤T → sees c f →
          e.2=f.2 ∧ (e.1-start).val≤(f.1-start).val+D) : WindowCover flags T D P := by
  classical
  intro start
  obtain ⟨codes,sees,count,all,same⟩ := available start
  let members (c : C) := flags.filter (fun e => (e.1-start).val≤T ∧ sees c e)
  let used := codes.filter (fun c => (members c).Nonempty)
  have least (c : used) : ∃ e∈members c.val, ∀ f∈members c.val, (e.1-start).val≤(f.1-start).val :=
    exists_min_image (members c.val) (fun f => (f.1-start).val) ((mem_filter.mp c.property).2)
  choose rep belongs leastTime using least
  let band (c : used) := ((rep c).2,((rep c).1-start).val)
  refine ⟨univ.image band,card_image_le.trans (by simpa using (card_filter_le _ _).trans count),?_⟩
  intro e he localTime
  obtain ⟨c,hc,yes⟩ := all e he localTime
  have mem : e∈members c := mem_filter.mpr ⟨he,localTime,yes⟩
  let u : used := ⟨c,mem_filter.mpr ⟨hc,e,mem⟩⟩
  obtain ⟨ok,small,has⟩ := mem_filter.mp (belongs u)
  have close := same c hc e he localTime yes (rep u) ok small has
  exact ⟨band u,mem_image.mpr ⟨u,mem_univ _,rfl⟩,close.1,leastTime u e mem,close.2⟩

/-- A band completely covered by paid individual pads cannot be long:
its first P(D+2L+1)+1 consecutive padded positions would exhaust the
capacity of one encompassing window. This gives the component hypothesis
of the circular repair directly for every cut, including boundary pads. -/
theorem component_labels (flags : Finset (ZMod M × Flag)) (cover : WindowCover flags T D P)
    (fit : P*(D+2*L+1)+2*L≤T) (short : T<M) (cut : ZMod M) (band : Band)
    (last : band.last∈(linearFlags flags cut).image Prod.fst)
    (paid : band.pad L ⊆ linearPads flags L cut) :
    (labelsIn (linearFlags flags cut) band).card≤P := by
  classical
  let K := P*(D+2*L+1)
  obtain ⟨e0,he0,lt0⟩ := mem_image.mp last
  obtain ⟨actual,_,rfl⟩ := mem_image.mp he0
  have endTime : band.last<M := lt0 ▸ (actual.1-cut).val_lt
  have width : band.last<band.first+K+1 := by
    by_contra! long
    let start := cut+(band.first:ZMod M)-(L:ZMod M)
    obtain ⟨bands,count,funds⟩ := cover start
    let pay (b : Flag × Nat) := Icc b.2 (b.2+D+2*L)
    have inc : (range (K+1)).image (fun n => n+2*L)⊆bands.biUnion pay := by
      intro z hz
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
      have nK := mem_range.mp hn
      have point : band.first+n∈band.pad L := mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨time,ht,atTime⟩ := mem_image.mp (paid point)
      obtain ⟨⟨e,a⟩,ha,eq⟩ := mem_image.mp ht
      obtain ⟨flag,offset⟩ := mem_product.mp ha
      have off := mem_range.mp offset
      change e.1-(L:ZMod M)+(a:ZMod M)=time at eq
      let m := n+2*L-a
      have small : m≤T := by dsimp [m,K] at *; omega
      have tm : time-cut=(band.first:ZMod M)+n := by
        have h := congrArg (fun z : Nat => (z:ZMod M)) atTime
        simpa only [ZMod.natCast_zmod_val,Nat.cast_add] using h
      have guard : e.1-start=(m:ZMod M) := by
        dsimp [start,m]; rw [Nat.cast_sub (by omega : a≤n+2*L)]; push_cast; linear_combination eq+tm
      have repr : (e.1-start).val=m := by rw [guard,ZMod.val_natCast_of_lt (small.trans_lt short)]
      obtain ⟨b,hb,_,lower,upper⟩ := funds e flag (repr ▸ small)
      rw [repr] at lower upper
      exact mem_biUnion.mpr ⟨b,hb,mem_Icc.mpr ⟨by dsimp [m] at lower; omega,by dsimp [m] at upper; omega⟩⟩
    have size (b) (_ : b∈bands) : (pay b).card≤D+2*L+1 := by simp [pay]; omega
    have ct := (card_le_card inc).trans (card_biUnion_le_card_mul bands pay _ size)
    rw [card_image_of_injective _ (fun i j eq => Nat.add_right_cancel eq),card_range] at ct
    have lim := Nat.mul_le_mul_right (D+2*L+1) count
    dsimp [K] at ct; omega
  let start := cut+(band.first:ZMod M)
  obtain ⟨bands,count,allocation⟩ := cover start
  apply (card_le_card (t := bands.image Prod.fst) _).trans (card_image_le.trans count)
  intro label mem
  obtain ⟨e,he,rfl⟩ := mem_image.mp mem
  obtain ⟨inE,lb,ub⟩ := mem_filter.mp he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp inE
  change band.first≤(f.1-cut).val at lb
  change (f.1-cut).val≤band.last at ub
  have repr : (f.1-start).val=(f.1-cut).val-band.first := by
    have id : f.1-start=(((f.1-cut).val-band.first:Nat):ZMod M) := by
      rw [Nat.cast_sub lb,ZMod.natCast_zmod_val]; dsimp [start]; abel
    rw [id,ZMod.val_natCast_of_lt ((Nat.sub_le ..).trans_lt (f.1-cut).val_lt)]
  have lim : (f.1-start).val≤T := by rw [repr]; dsimp [K] at width; omega
  obtain ⟨b,mem,label,_,_⟩ := allocation f hf lim
  exact mem_image.mpr ⟨b,mem,label.symm⟩

theorem repair_palette (flags : Finset (ZMod M × Flag)) {r : Nat} (hr : 4096≤r) (space : 6500*r<M)
    (localCover : WindowCover flags (6500*r) (32*r) 195) :
    ∀ (cut : ZMod M) (b : Band), b.first∈(linearFlags flags cut).image Prod.fst →
      b.last∈(linearFlags flags cut).image Prod.fst →
      b.pad (391+2) ⊆ linearPads flags (391+2) cut →
      2*(labelsIn (linearFlags flags cut) b).card<391 := by
  intro cut b _ last paid
  have cap := component_labels flags localCover (L := 391+2) (by omega) space cut b last paid
  omega

end Round4.PeriodicRepair

