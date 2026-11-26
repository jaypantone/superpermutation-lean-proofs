import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Round4.Catalogue
open Finset
attribute [local instance 10] Classical.propDecidable
variable {M free : Nat} [NeZero M]

def ordinarySites (q : Fin (free+1) → ZMod M) := univ.image q

/-- The last labelled site is the dependent negative sum. -/
def completeSample (u : Fin free → ZMod M) : Fin (free+1) → ZMod M :=
  Fin.lastCases (-∑ i, u i) u

omit [NeZero M] in
theorem completeSample_sum (u : Fin free → ZMod M) : ∑ i, completeSample u i = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [completeSample]

omit [NeZero M] in
theorem completeSample_restrict (q : Fin (free+1) → ZMod M) (zero : ∑ i, q i = 0) :
    completeSample (fun i => q i.castSucc) = q := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_castSucc] at zero
    simp [completeSample]; linear_combination -zero
  · simp [completeSample]

/-- Geometry, truncation of every site, and the two *chosen sites* are all
functions of the finished unordered set. For the paper, choose the adjacent
pair at the least exceptional sorted index, or the empty set if none exists. -/
def badSample (allowed : Finset (ZMod M)) (geometry : Finset (ZMod M) → Prop)
    (chosen : Finset (ZMod M) → Finset (ZMod M)) (q : Fin (free+1) → ZMod M) : Prop :=
  Function.Injective q ∧ (∑ i, q i) = 0 ∧ ordinarySites q ⊆ allowed ∧ geometry (ordinarySites q) ∧
    (chosen (ordinarySites q)).card = 2 ∧ chosen (ordinarySites q) ⊆ ordinarySites q

omit [NeZero M] in
private theorem reindex_sites (q : Fin (free+1) → ZMod M) (e : Equiv.Perm (Fin (free+1))) :
    ordinarySites (q ∘ e) = ordinarySites q := by
  ext x; simp only [ordinarySites,mem_image,mem_univ,true_and,Function.comp_apply]
  exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨i,h⟩ => ⟨e.symm i,by simpa using h⟩⟩

omit [NeZero M] in
private theorem reindex_bad {allowed geometry chosen} {q : Fin (free+1) → ZMod M}
    (good : badSample allowed geometry chosen q) (e : Equiv.Perm (Fin (free+1))) :
    badSample allowed geometry chosen (q ∘ e) := by
  obtain ⟨inj,zero,rest⟩ := good
  exact ⟨inj.comp e.injective,(Equiv.sum_comp e q).trans zero,by simpa only [reindex_sites] using rest⟩

/-- Exact exchangeability correction, counted in the experiment that first
truncates its independent inputs. Of the bad draws, the fraction whose chosen
pair avoids the dependent site is exactly (free−1)/(free+1). -/
theorem independent_pair_count (allowed : Finset (ZMod M)) (geometry : Finset (ZMod M) → Prop)
    (chosen : Finset (ZMod M) → Finset (ZMod M)) (hf : 1 ≤ free) :
    let bad := (Fintype.piFinset (fun _ : Fin free => allowed)).filter
      (fun u => badSample allowed geometry chosen (completeSample u))
    let avoids := bad.filter fun u => completeSample u (Fin.last free) ∉ chosen (ordinarySites (completeSample u))
    (free+1)*avoids.card = (free-1)*bad.card := by
  classical
  let S : Finset (Fin (free+1) → ZMod M) := univ.filter (badSample allowed geometry chosen)
  let hit (q : Fin (free+1) → ZMod M) (i : Fin (free+1)) := q i ∈ chosen (ordinarySites q)
  let atIndex (i : Fin (free+1)) := S.filter (fun q => hit q i)
  have relabel (i j : Fin (free+1)) : (atIndex i).card = (atIndex j).card := by
    let e := Equiv.swap i j
    let flip (q : Fin (free+1) → ZMod M) := q ∘ e
    have inv (q : Fin (free+1) → ZMod M) : flip (flip q) = q := by
      funext n; simp [flip,e]
    have maps (a b : Fin (free+1)) (eb : e b = a) (q : Fin (free+1) → ZMod M) (hq : q ∈ atIndex a) :
        flip q ∈ atIndex b := by
      obtain ⟨mem,memhit⟩ := mem_filter.mp hq
      have hb : badSample allowed geometry chosen q := (mem_filter.mp mem).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,reindex_bad hb e⟩,?_⟩
      change (q ∘ e) b ∈ chosen (ordinarySites (q ∘ e))
      rw [reindex_sites,Function.comp_apply,eb]; exact memhit
    apply card_bij (fun q _ => flip q) (maps i j (Equiv.swap_apply_right _ _))
    · intro q _ v _ h
      exact (inv q).symm.trans ((congrArg flip h).trans (inv v))
    · intro q hq
      exact ⟨flip q,maps j i (Equiv.swap_apply_left _ _) q hq,inv q⟩
  have two (q) (hq : q ∈ S) : (univ.filter (hit q)).card = 2 := by
    obtain ⟨inj,_,_,_,count,sub⟩ := (mem_filter.mp hq).2
    have eq : (univ.filter (hit q)).image q = chosen (ordinarySites q) := by
      ext z
      constructor
      · rintro hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; exact (mem_filter.mp hi).2
      · intro hz
        obtain ⟨i,_,e⟩ := mem_image.mp (sub hz)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,show q i ∈ chosen (ordinarySites q) from e.symm ▸ hz⟩,e⟩
    exact (card_image_of_injective _ inj).symm.trans ((congrArg Finset.card eq).trans count)
  let last := Fin.last free
  have incidence : (free+1)*(atIndex last).card = S.card*2 := calc
    _ = ∑ i, (atIndex i).card := by
      calc
        _ = ∑ _i : Fin (free+1), (atIndex last).card := by simp
        _ = _ := sum_congr rfl (fun i _ => (relabel i last).symm)
    _ = ∑ i : Fin (free+1), ∑ q ∈ S, (if hit q i then 1 else 0 : Nat) :=
      sum_congr rfl (fun i _ => (Finset.sum_boole (R := Nat) (fun q => hit q i) S).symm)
    _ = ∑ q ∈ S, ∑ i : Fin (free+1), (if hit q i then 1 else 0 : Nat) := sum_comm
    _ = ∑ q ∈ S, (univ.filter (hit q)).card := sum_congr rfl (fun q _ => Finset.sum_boole (R := Nat) (hit q) univ)
    _ = ∑ _q ∈ S, 2 := sum_congr rfl two
    _ = _ := by simp
  let avoid := S.filter (fun q => ¬hit q last)
  have split : (atIndex last).card + avoid.card = S.card := card_filter_add_card_filter_not ..
  have coef : free-1+2=free+1 := by omega
  have countFull : (free+1)*avoid.card = (free-1)*S.card := by
    have h := congrArg (fun x => (free+1)*x) split
    have s := congrArg (fun x => x*S.card) coef
    change (free+1)*(_+_) = _ at h
    change (free-1+2)*S.card = _ at s
    rw [Nat.mul_add,incidence] at h; rw [Nat.add_mul] at s
    omega
  let T := (Fintype.piFinset (fun _ : Fin free => allowed)).filter
    (fun u => badSample allowed geometry chosen (completeSample u))
  have quotient (P : (Fin (free+1) → ZMod M) → Prop) [DecidablePred P] :
      (T.filter (fun u => P (completeSample u))).card = (S.filter P).card := by
    apply card_bij (fun u _ => completeSample u)
    · intro u hu
      obtain ⟨mem,ok⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mem).2⟩,ok⟩
    · intro u _ v _ e
      funext i; simpa [completeSample] using congrFun e i.castSucc
    · intro q hq
      obtain ⟨mem,ok⟩ := mem_filter.mp hq
      have good : badSample allowed geometry chosen q := (mem_filter.mp mem).2
      let u := fun i : Fin free => q i.castSucc
      have eq : completeSample u = q := completeSample_restrict q good.2.1
      refine ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,eq ▸ good⟩,eq ▸ ok⟩,eq⟩
      intro i; exact good.2.2.1 (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  have allCount : T.card = S.card := by simpa using quotient (fun _ => True)
  change (free+1)*(T.filter (fun u => ¬hit (completeSample u) last)).card = (free-1)*T.card
  rw [quotient (fun q => ¬hit q last),allCount]; exact countFull

end Round4.Catalogue
