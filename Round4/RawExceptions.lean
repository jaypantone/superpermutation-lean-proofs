import Round4.IndependentPairLoss
import Round4.ExceptionalErasure

namespace Round4.Catalogue
open Finset
variable {M : Nat} [NeZero M]

def exceptionStart (M r h : Nat) : ZMod M := -(2*(h:ZMod M)+10*r)

/-- An ordered exceptional pair expressed only through the completed set of
ordinary sites. All other ordinary sites avoid the specified line interval. -/
def PairWitness (r h : Nat) (S : Finset (ZMod M)) (u v : ZMod M) : Prop :=
  u ∈ S ∧ v ∈ S ∧ u.val < v.val ∧ v.val-u.val ≤ h ∧ h-6 ≤ v.val ∧
    (∃ t < 2*h+20*r+1, u+((r-1:Nat):ZMod M)*v = exceptionStart M r h+t) ∧
    ∀ x ∈ S, x≠u → x≠v → x ∉ holeBefore h v

def ordinarySet {nOrd : Nat} (q : Shape nOrd M) : Finset (ZMod M) :=
  univ.image (fun i : Fin nOrd => ((q i.succ).val : ZMod M))

theorem pair_of_exception {nOrd h : Nat} (q : Shape nOrd M) (sorted : StrictMono q)
    (gaps : ∀ i : Fin nOrd, (q i.succ).val-(q i.castSucc).val ≤ h)
    (exception : WideException h q) : ∃ u v, PairWitness (nOrd+2) h (ordinarySet q) u v := by
  obtain ⟨j,prev,adj,span,e,lo,hi,eq⟩ := exception
  let u : ZMod M := (q j.castSucc).val
  let v : ZMod M := (q j.succ).val
  have uv : u.val = (q j.castSucc).val := ZMod.val_natCast_of_lt (q _).isLt
  have vv : v.val = (q j.succ).val := ZMod.val_natCast_of_lt (q _).isLt
  have ord : (q j.castSucc).val < (q j.succ).val := sorted Fin.castSucc_lt_succ
  have jm : j.castSucc ≠ (0 : Fin (nOrd+1)) := by intro a; have := congrArg Fin.val a; simp at this; omega
  obtain ⟨a,ea⟩ := Fin.exists_succ_eq_of_ne_zero jm
  have um : u ∈ ordinarySet q := mem_image.mpr ⟨a,mem_univ _,by simp [ea,u]⟩
  have vm : v ∈ ordinarySet q := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  refine ⟨u,v,um,vm,by omega,by rw [vv,uv]; exact gaps j,by omega,?_,?_⟩
  · let t := (e+2*(h:ℤ)+10*(nOrd+2)).toNat
    have tv : (t:ℤ) = e+2*(h:ℤ)+10*(nOrd+2) := Int.toNat_of_nonneg (by omega)
    refine ⟨t,by omega,?_⟩
    have cast := congrArg (fun z : ℤ => (z : ZMod M)) tv
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at cast
    change (q j.castSucc).val + (((nOrd+2-1):Nat):ZMod M)*(q j.succ).val = _
    rw [show nOrd+2-1=nOrd+1 by omega,Nat.cast_add,Nat.cast_one,eq]
    simp only [exceptionStart,Nat.cast_add,Nat.cast_ofNat]
    linear_combination -cast
  · intro x hx nu nv hin
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,zeq⟩ := mem_image.mp hin
    obtain ⟨low,up⟩ := mem_Ico.mp hz
    have vz := congrArg ZMod.val zeq
    rw [ZMod.val_natCast_of_lt (up.trans v.val_lt),ZMod.val_natCast_of_lt (q _).isLt] at vz
    have ilt : i.succ < j.succ := by
      apply sorted.lt_iff_lt.mp; change (q i.succ).val < (q j.succ).val; omega
    have neq : i.succ ≠ j.castSucc := by rintro h; apply nu; rw [h]
    have ip : i.succ ≤ prev := by
      have neval : i.succ.val ≠ j.val := fun a => neq (Fin.ext a)
      change i.succ.val ≤ prev.val; change i.succ.val < j.val+1 at ilt; omega
    have zle : (q i.succ).val ≤ (q prev).val := sorted.monotone ip
    have pord : prev < j.succ := by change prev.val < j.val+1; omega
    have fl : (q prev).val ≤ (q j.succ).val := (sorted pord).le
    omega

/-- A fixed choice based on the unordered completed set preserves label
symmetry. Any one witnessing pair gives the same counting correction. -/
noncomputable def chosenException (r h : Nat) (S : Finset (ZMod M)) : Finset (ZMod M) := by
  classical
  exact if ex : ∃ u v, PairWitness r h S u v then {ex.choose,ex.choose_spec.choose} else ∅

private theorem chosen_spec {r h : Nat} {S : Finset (ZMod M)}
    (ex : ∃ u v, PairWitness r h S u v) :
    ∃ u v, PairWitness r h S u v ∧ chosenException r h S = {u,v} :=
  ⟨_,_,ex.choose_spec.choose_spec,by classical simp [chosenException,ex]⟩

attribute [local instance 10] Classical.propDecidable

/-- The numerator of the full exceptional-pair loss under truncated iid
sampling. It includes pairs containing the dependent site and is uniform
over additional intrinsic geometry tests. -/
theorem raw_exception_bound (free J r h : Nat) (hf : 1 ≤ free) (hJ : J ≤ M)
    (hr : 0 < r) (div : r ∣ M) (long : 22*r+2 < h) (geometry : Finset (ZMod M) → Prop) :
    let A := truncatedSites M J
    let draws := Fintype.piFinset (fun _ : Fin free => A)
    let bad := draws.filter fun w =>
      let q := completeSample w
      Function.Injective q ∧ ordinarySites q ⊆ A ∧ geometry (ordinarySites q) ∧
        ∃ u v, PairWitness r h (ordinarySites q) u v
    (free-1)*bad.card ≤ (free+1)*(free*(free-1)*(6*h^2)*(J-(h-6))^(free-2)) := by
  classical
  let A := truncatedSites M J
  let sel := chosenException (M := M) r h
  let D := Fintype.piFinset (fun _ : Fin free => A)
  let B := D.filter (fun w => badSample A geometry sel (completeSample w))
  let last := Fin.last free
  let F := B.filter fun w => completeSample w last ∉ sel (ordinarySites (completeSample w))
  have ratio : (free+1)*F.card=(free-1)*B.card := independent_pair_count A geometry sel hf
  have iffBad (w : Fin free → ZMod M) : badSample A geometry sel (completeSample w) ↔
      Function.Injective (completeSample w) ∧ ordinarySites (completeSample w) ⊆ A ∧
      geometry (ordinarySites (completeSample w)) ∧ ∃ u v, PairWitness r h (ordinarySites (completeSample w)) u v := by
    constructor
    · rintro ⟨inj,_,subset,geo,card,_⟩
      refine ⟨inj,subset,geo,?_⟩; by_contra! no
      have empty : sel (ordinarySites (completeSample w)) = ∅ := by
        simp only [sel,chosenException,dite_eq_right (show ¬∃ u v, PairWitness r h (ordinarySites (completeSample w)) u v by simpa using no)]
      rw [empty,card_empty] at card; omega
    · rintro ⟨inj,subset,geo,ex⟩
      obtain ⟨u,v,hu,eq⟩ := chosen_spec ex
      have ne : u ≠ v := by rintro rfl; have := hu.2.2.1; omega
      exact ⟨inj,completeSample_sum w,subset,geo,by simp [sel,eq,ne],by
        intro x hx; simp only [sel,eq,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl; exact hu.1; exact hu.2.1⟩
  have loss := independent_pair_loss J r h hJ hr div long (exceptionStart M r h) F (by
    intro w hw
    obtain ⟨wb,avoid⟩ := mem_filter.mp hw
    obtain ⟨wd,bad⟩ := mem_filter.mp wb
    have allowed : ∀ i, w i ∈ A := Fintype.mem_piFinset.mp wd
    obtain ⟨inj,_,_,ex⟩ := (iffBad w).mp bad
    obtain ⟨u,v,W,selEq⟩ := chosen_spec ex
    change completeSample w last ∉ chosenException r h _ at avoid
    rw [selEq] at avoid
    have get (x : ZMod M) (hx : x ∈ ordinarySites (completeSample w)) (nx : completeSample w last ≠ x) :
        ∃ i, w i = x := by
      obtain ⟨k,_,ek⟩ := mem_image.mp hx
      refine Fin.lastCases (fun e => (nx e).elim) (fun a e => ⟨a,by simpa [completeSample] using e⟩) k ek
    obtain ⟨i,ei⟩ := get u W.1 (fun e => avoid (by rw [e]; simp))
    obtain ⟨j,ej⟩ := get v W.2.1 (fun e => avoid (by rw [e]; simp))
    obtain ⟨_,_,lt,close,left,test,other⟩ := W
    refine ⟨allowed,i,j,?_,by rwa [ei,ej],by rwa [ei,ej],by rwa [ej],?_,by rwa [ei,ej],?_⟩
    · intro same; subst j; rw [← ei,← ej] at lt; omega
    · obtain ⟨b,hb,eq⟩ := mem_image.mp (allowed j)
      rw [← eq,ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hJ)]; exact mem_range.mp hb
    · intro k ni nj
      have spec (a : Fin free) : completeSample w a.castSucc = w a := by simp [completeSample]
      have winj : Function.Injective w := by
        intro a b eq; exact Fin.castSucc_injective _ (inj (by simpa only [spec] using eq : completeSample w a.castSucc = completeSample w b.castSucc))
      rw [ej]; apply other
      · exact mem_image.mpr ⟨k.castSucc,mem_univ _,spec k⟩
      · rw [← ei]; exact winj.ne ni
      · rw [← ej]; exact winj.ne nj)
  dsimp only
  have equal : B = D.filter (fun w => Function.Injective (completeSample w) ∧ ordinarySites (completeSample w) ⊆ A ∧
      geometry (ordinarySites (completeSample w)) ∧ ∃ u v, PairWitness r h (ordinarySites (completeSample w)) u v) := by
    ext w; simp only [B,mem_filter,iffBad]
  rw [← equal,← ratio]; exact Nat.mul_le_mul_left _ loss

end Round4.Catalogue
