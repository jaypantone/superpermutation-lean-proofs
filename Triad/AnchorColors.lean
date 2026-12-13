import Triad.Residents
import Triad.Wheels
import Triad.Slabs

/-! Fix the last resident and normalize the principal color to its
color. Half of the selected assignments use an old offset in {0,1}. -/
namespace Barrier.Lap
noncomputable section
open Hooks Finset
open scoped Classical Fin.CommRing

def anchor (x : U) := if x=center then north else center
theorem different (x : U) : x≠anchor x := by
  by_cases e : x=center
  · subst x
    simp [anchor]
    decide
  simp [anchor,e]

def normal (x : U) := univ.filter (fun f : Residue => f x=f (anchor x))

theorem rep (x : U) : Rep x (normal x) := by
  intro f
  refine ⟨Function.update f x (f (anchor x)),⟨?_,?_⟩,?_⟩
  · simp [normal,(different x).symm]
  · intro i ne; simp [ne]
  intro g u
  funext i
  by_cases h : i=x
  · subst i
    rw [Function.update_self,(mem_filter.mp u.1).2,u.2 _ (different x).symm]
  simp [h,u.2 _ h]

theorem normal_count (x : U) : (normal x).card=4^15 := by
  have g := expand_count univ mem_univ x (normal x) (rep x) (fun _ => True) (fun _ => Iff.rfl)
  have q : Fintype.card F=4 := by simp [F]
  simp only [filter_true_of_mem fun _ _ => True.intro,card_univ,Residue,
    Fintype.card_fun,q,sixteen] at g
  omega

def flip (f : Residue) : Residue := fun i => f i+al
theorem double_flip (f : Residue) : flip (flip f)=f := by
  funext i
  simp only [flip,add_assoc,self,add_zero]

def bottomBit (x : U) (f : Residue) := (f (anchor x)).2=0
theorem flips (x : U) (f : Residue) : bottomBit x (flip f) ↔ ¬bottomBit x f := by
  exact (show ∀ t : F, (t+al).2=0 ↔ t.2≠0 by decide +kernel) _

theorem stable {x : U} {f : Residue} (h : f∈selectCell (normal x) x) :
    flip f∈selectCell (normal x) x := by
  obtain ⟨q,t⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,congrArg (· + al) (mem_filter.mp q).2⟩
  unfold flip Select
  rw [Hooks.rotate]
  exact t

def palette (x : U) := (selectCell (normal x) x).filter (bottomBit x)

theorem color_count (x : U) : 16*(palette x).card=2*4^14 := by
  let Y := selectCell (normal x) x
  have h : (palette x).card=(Y.filter (fun f => ¬bottomBit x f)).card := by
    apply card_bij' (fun f _ => flip f) (fun f _ => flip f)
    · intro f u
      obtain ⟨a,b⟩ := mem_filter.mp u
      exact mem_filter.mpr ⟨stable a,fun q => (flips _ _).mp q b⟩
    · intro f u
      obtain ⟨a,b⟩ := mem_filter.mp u
      exact mem_filter.mpr ⟨stable a,(flips _ _).mpr b⟩
    · exact fun _ _ => double_flip _
    exact fun _ _ => double_flip _
  have w : (palette x).card+(Y.filter (fun f => ¬bottomBit x f)).card=Y.card :=
    card_filter_add_card_filter_not _
  have c : 16*Y.card=4^15 := (residents x _ (rep x)).trans (normal_count _)
  omega

def shade (t : F) : ℕ := t.1.val+2*t.2.val
theorem shade_bound (t : F) : shade t<4 := by unfold shade;omega
theorem shade_dye (t : F) : dye (shade t)=t := by revert t;decide +kernel

def origin (x : U) (f : Residue) := shade (f (anchor x))
theorem start {x : U} {f : Residue} (h : f∈palette x) : origin x f<2 := by
  have z : (f (anchor x)).2=0 := (mem_filter.mp h).2
  unfold origin shade
  rw [z]
  omega

end
end Barrier.Lap

