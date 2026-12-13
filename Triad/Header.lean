import Triad.RecordCode

/-! Header and the unique zero phase. We also check the phase copy
mechanism so that latent data are identical across a putative transfer. -/
namespace Barrier.Marker
noncomputable section
open Ledger
open scoped Classical

abbrev Label := ℕ × ℕ
abbrev Phase := ℕ × ℕ
def unit (a : Label) : Label → Digit := fun k => if k=a then 1 else 0

theorem orientation {a b : Label} (ne : a≠b) (k : Label) :
    (unit b k - unit a k = 1 ↔ k=b) ∧ (unit b k - unit a k = -1 ↔ k=a) := by
  by_cases h : k=a
  · subst k
    simp only [unit,ite_eq_right ne,ite_true,zero_sub]
    exact ⟨iff_of_false (by decide) ne,True.intro⟩
  by_cases u : k=b
  · subst k
    simp only [unit,ite_eq_right h,ite_true,sub_zero]
    exact ⟨True.intro,iff_of_false (by decide) h⟩
  simp only [unit,ite_eq_right h,ite_eq_right u,sub_zero]
  exact ⟨iff_of_false (by decide) u,iff_of_false (by decide) h⟩

theorem header {a b c d : Label} (cd : c≠d)
    (eq : ∀ k, unit b k - unit a k = unit d k - unit c k) : a=c ∧ b=d := by
  have ne : a≠b := by
    rintro rfl
    have e := (orientation cd d).1.mpr rfl
    rw [← eq,sub_self] at e
    exact zero_ne_one e
  exact ⟨(orientation cd a).2.mp ((eq a).symm.trans ((orientation ne a).2.mpr rfl)),
    (orientation cd b).1.mp ((eq b).symm.trans ((orientation ne b).1.mpr rfl))⟩

structure Face where
  time : ℕ
  kind : ℕ
  level : ℕ

def Face.label (a : Face) : Label := (a.time%64,a.kind)
def Face.phase (a : Face) : Phase := (a.kind,a.level)
def Face.parity (a : Face) := a.time%2

abbrev Latent := Phase → Stream

def park (a : Face) (x : Latent) : Latent :=
  fun p => if p=a.phase then 0 else x p

def showAt (a : Face) (v : Stream) : ℕ → Stream :=
  fun i => if i=a.parity then v else 0

def incAt (p : Phase) (v : Stream) : Latent := fun k => if k=p then v else 0

structure Tag (S : Type*) where
  face : Face
  hidden : Latent
  value : S
  live : ∀ p, hidden p ≠ 0

structure Move {S : Type*} (enc : Phase → Stream → S → Stream) (x y : Tag S)
    (a b : Face) (old new : Stream) (u v : S) : Prop where
  kind : a.kind≠b.kind
  clock : b.time=a.time+1
  label : ∀ k, unit y.face.label k - unit x.face.label k = unit b.label k - unit a.label k
  phase : ∀ k, park y.face y.hidden k - park x.face x.hidden k =
    incAt a.phase old k - incAt b.phase new k
  copies : ∀ i,
    showAt y.face (enc y.face.phase (y.hidden y.face.phase) y.value) i -
      showAt x.face (enc x.face.phase (x.hidden x.face.phase) x.value) i =
    showAt b (enc b.phase new v) i - showAt a (enc a.phase old u) i

variable {S : Type*} {enc : Phase → Stream → S → Stream} {x y : Tag S}
  {a b : Face} {old new : Stream} {u v : S}

namespace Move

variable (m : Move enc x y a b old new u v)
include m

theorem headers : x.face.label=a.label ∧ y.face.label=b.label :=
  header (fun e => m.kind (congrArg Prod.snd e)) m.label

theorem phases : x.face.phase=a.phase ∧ y.face.phase=b.phase := by
  obtain ⟨l,r⟩ := m.headers
  have h : x.face.kind=a.kind := congrArg Prod.snd l
  have k : y.face.kind=b.kind := congrArg Prod.snd r
  have xy : x.face.phase ≠ y.face.phase := fun e =>
    m.kind (h.symm.trans ((congrArg Prod.fst e).trans k))
  have xb : x.face.phase ≠ b.phase := fun e =>
    m.kind (h.symm.trans (congrArg Prod.fst e))
  have ya : y.face.phase ≠ a.phase := fun e =>
    m.kind ((congrArg Prod.fst e.symm).trans k)
  constructor
  · by_contra xa
    have z := m.phase x.face.phase
    simp only [park,incAt,ite_eq_right xy,ite_eq_right xb,ite_eq_right xa,ite_true,sub_zero] at z
    exact y.live _ z
  by_contra yb
  have z := m.phase y.face.phase
  simp only [park,incAt,ite_eq_right xy.symm,ite_eq_right ya,ite_eq_right yb,
    ite_true,sub_zero,zero_sub,neg_eq_zero] at z
  exact x.live _ z

theorem uncopy (injective : ∀ p i j r s, enc p i r = enc p j s → i=j ∧ r=s) :
    x.hidden x.face.phase=old ∧ x.value=u ∧ y.hidden y.face.phase=new ∧ y.value=v := by
  have l : x.face.time%64=a.time%64 := congrArg Prod.fst m.headers.1
  have r : y.face.time%64=b.time%64 := congrArg Prod.fst m.headers.2
  have e := m.clock
  have p : x.face.parity=a.parity := by unfold Face.parity; omega
  have q : y.face.parity=b.parity := by unfold Face.parity; omega
  have ne : a.parity ≠ b.parity := by unfold Face.parity; omega
  have atA := m.copies a.parity
  have atB := m.copies b.parity
  simp only [showAt,p,q,ite_eq_right ne,ite_eq_right ne.symm,ite_true,
    sub_zero,zero_sub,neg_inj] at atA atB
  obtain ⟨s,t⟩ := m.phases
  rw [← s] at atA
  rw [← t] at atB
  exact ⟨(injective _ _ _ _ _ atA).1,(injective _ _ _ _ _ atA).2,injective _ _ _ _ _ atB⟩

theorem latent (inj : ∀ p i j r s, enc p i r = enc p j s → i=j ∧ r=s) :
    x.hidden=y.hidden := by
  obtain ⟨s,t⟩ := m.phases
  obtain ⟨l,_,r,_⟩ := m.uncopy inj
  rw [s] at l
  rw [t] at r
  funext k
  have z := m.phase k
  have ne : a.phase ≠ b.phase := fun e => m.kind (congrArg Prod.fst e)
  by_cases e : k=a.phase
  · subst k
    simpa only [park,incAt,s,t,ite_eq_right ne,ite_true,sub_zero,← l,eq_comm] using z
  by_cases h : k=b.phase
  · subst k
    simpa only [park,incAt,s,t,ite_eq_right ne.symm,ite_true,zero_sub,neg_inj,← r] using z
  simpa only [park,incAt,s,t,ite_eq_right h,ite_eq_right e,sub_self,
    sub_eq_zero,eq_comm] using z

end Move
end
end Barrier.Marker


