import Triad.Crossing
import Mathlib.Data.Finset.Card

/-! One box, with a full tag and a mask of usable blocks in each
section. A skipped block contributes no successes. Its active sites
still contribute to the modular mass. The grade is clipped at nine,
the highest threshold used by the proof. -/
namespace Barrier
noncomputable section
open Triad Finset
open scoped Classical

abbrev Pin (U : Type*) (s t : ℕ) := U × Site s t
abbrev Paint (U : Type*) (s t : ℕ) := Pin U s t → Color

structure Panel (U : Type*) (s t : ℕ) where
  allowed : U → Prop
  sites : Finset (Pin U s t)
  enabled : U → Block s → Prop
  full : ∀ u l, enabled u l → ∀ k, (u,(l,k)) ∈ sites

namespace Panel
variable {s t : ℕ} {U : Type*} (P : Panel U s t)
  (F : Paint U s t) (u : U) (x : Tag s)

def path : Path s t := fun l k => F (u,(key x l,k))

def useMask : Mask s := fun l => P.enabled u (key x l)

def view : Section s t := ⟨x,path F u x,P.useMask u x⟩

def hits : Finset (Fin s) :=
  univ.filter (fun l => P.useMask u x l ∧ active (path F u x) x l)

def score := (P.hits F u x).card

def possible (n : ℕ) := n=9 ∨ ∃ u, P.allowed u ∧ ∃ x, P.score F u x=n

private theorem bounded : ∃ n, P.possible F n := ⟨9,Or.inl rfl⟩

def grade := Nat.find (P.bounded F)

def tint (c : Color) : Digit := c.val

def mass : Digit := ∑ a ∈ P.sites, tint (F a)

theorem grade_le (h : P.allowed u) : P.grade F ≤ P.score F u x :=
  Nat.find_min' (P.bounded F) (Or.inr ⟨u,h,x,rfl⟩)

theorem grade_spec : P.possible F (P.grade F) := Nat.find_spec (P.bounded F)

theorem clipped : P.grade F ≤ 9 := Nat.find_min' (P.bounded F) (Or.inl rfl)

theorem success : 0 < P.score F u x ↔ ∃ i, (P.view F u x).out i := by
  unfold score
  rw [card_pos]
  constructor
  · intro h
    let l := (P.hits F u x).min' h
    obtain ⟨_,on,f⟩ := mem_filter.mp (min'_mem (P.hits F u x) h)
    obtain ⟨k,c⟩ := active_iff.mp f
    refine ⟨(l,k),?_,on,c⟩
    intro j jl enabled act
    exact jl.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ _,enabled,act⟩))
  rintro ⟨i,_,e,v⟩
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,e,active_iff.mpr ⟨_,v⟩⟩⟩

theorem usable (al : P.allowed u) (ready : 1 ≤ P.grade F) :
    (∃ i, (P.view F u x).out i) ∧ (∃ i, (P.view F u x).back i) := by
  have pos : 0 < P.score F u x := Nat.le_trans ready (P.grade_le F u x al)
  exact ⟨(P.success F u x).mp pos,same_domain.mp ((P.success F u x).mp pos)⟩

variable {P F u x} {G : Paint U s t} {a : Pin U s t}

theorem one_depth (off : ∀ k, k ≠ a → F k=G k) (u : U) (x : Tag s)
    (l : Fin s) (ne : l ≠ a.2.1.level) : path F u x l = path G u x l := by
  funext j
  apply off
  exact fun h => ne (congrArg (fun e : Pin U s t => e.2.1.level) h)

theorem close_score (P : Panel U s t) (off : ∀ k, k ≠ a → F k=G k) (u : U) (x : Tag s) :
    P.score F u x ≤ P.score G u x + 1 := by
  have sub : P.hits F u x ⊆ insert a.2.1.level (P.hits G u x) := by
    intro l mem
    rw [mem_insert]
    by_cases ne : l=a.2.1.level
    · exact Or.inl ne
    right
    have eq := one_depth off u x l ne
    obtain ⟨all,on,f⟩ := Finset.mem_filter.mp mem
    refine Finset.mem_filter.mpr ⟨all,on,?_⟩
    simpa only [active,invPath,eq] using f
  exact le_trans (card_le_card sub) (card_insert_le _ _)

theorem near (P : Panel U s t) (off : ∀ k, k ≠ a → F k=G k) :
    P.grade F ≤ P.grade G + 1 := by
  rcases P.grade_spec G with e|⟨u,l,x,g⟩
  · have := P.clipped F
    omega
  rw [← g]
  exact le_trans (P.grade_le _ _ _ l) (P.close_score off u x)

theorem tint_up (c : Color) : tint (up c) = tint c + 1 := by decide +revert

theorem change (live : a ∈ P.sites) (off : ∀ k, k ≠ a → F k=G k) (color : G a=up (F a)) :
    P.grade G ≤ P.grade F + 1 ∧ P.grade F ≤ P.grade G + 1 ∧ P.mass G=P.mass F + 1 := by
  refine ⟨P.near (a:=a) (fun k ne => (off k ne).symm),P.near off,?_⟩
  have eq : (∑ k ∈ P.sites.erase a, tint (G k)) = ∑ k ∈ P.sites.erase a, tint (F k) :=
    sum_congr rfl (fun k hk => congrArg tint (off k (mem_erase.mp hk).1).symm)
  unfold mass
  rw [← sum_erase_add _ _ live,← sum_erase_add P.sites (fun k => tint (F k)) live,
    eq,color,tint_up,add_assoc]

end Panel
end
end Barrier

