import Triad.Erasure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Equal residues for two successful deletions name a single gap,
with no restriction on the other tests or on the gap lengths. -/
namespace Barrier.Gap.Labels
noncomputable section
open Finset
variable {α ι : Type*} {L : Labels α} {d e : α → Hue} {x y : α} {s u t w : List α}

def modulus (L : Labels α) := 2*L.size+1

theorem equal_change {a b : ℤ} (la : -L.size≤a) (ua : a≤L.size)
    (lb : -L.size≤b) (ub : b≤L.size) (h : a%L.modulus=b%L.modulus) : a=b := by
  have tr (z : ℤ) (lo : -L.size≤z) (hi : z≤L.size) :
      z+L.size=(z%L.modulus+L.size%L.modulus)%L.modulus := by
    rw [← Int.add_emod]
    exact (Int.emod_eq_of_lt (by omega) (by unfold modulus; omega)).symm
  have e : a+L.size=b+L.size := by rw [tr a la ua,tr b lb ub,h]
  omega

theorem small (L : Labels α) (d : α → Hue) (s : List α) (x : α) (u : List α) :
    -L.size≤L.delta d s x u ∧ L.delta d s x u≤L.size := by
  obtain ⟨a,_,v⟩ := L.signed_change d s x u
  have := L.bound a
  have := L.positive a
  omega

theorem exact_delta (eq : L.delta d s x u%L.modulus=L.delta e t y w%L.modulus) :
    L.delta d s x u=L.delta e t y w :=
  equal_change (L.small _ _ _ _).1 (L.small _ _ _ _).2 (L.small _ _ _ _).1
    (L.small _ _ _ _).2 eq

theorem same_letter (eq : L.delta d s x u%L.modulus=L.delta e t y w%L.modulus) :
    ∃ a, a∈s++x::u ∧ a∈t++y::w := by
  obtain ⟨a,r,h⟩ := L.signed_change d s x u
  obtain ⟨b,v,k⟩ := L.signed_change e t y w
  have := L.positive a
  have := L.positive b
  have := exact_delta eq
  have q : a=b := L.unique (by omega)
  exact ⟨a,r,by rwa [q]⟩

variable [Fintype ι] (L : Labels α) (D : ι → α → Hue) (W : ι → List α)

def sum := ∑ i, L.weight (D i) (W i)
def check := L.sum D W % L.modulus

structure Deletes (i : ι) (x : α) (V : ι → List α) : Prop where
  site : ∃ s u, W i=s++x::u ∧ V i=s++u
  off : ∀ j, j ≠ i → W j=V j

variable {D W L} {i j : ι} {U V : ι → List α}

theorem sum_diff (e : ∀ j, j ≠ i → W j=V j) :
    L.sum D W-L.sum D V=L.weight (D i) (W i)-L.weight (D i) (V i) := by
  unfold sum
  rw [← sum_sub_distrib]
  exact Finset.sum_eq_single i (fun j _ ne => by rw [e _ ne,sub_self])
    (fun no => (no (mem_univ _)).elim)

theorem gap (a : Deletes W i x U) (b : Deletes W j y V)
    (unique : ∀ i j z, z∈W i → z∈W j → i=j) (same : L.check D U=L.check D V) :
    i=j := by
  obtain ⟨s,u,wi,ui⟩ := a.site
  obtain ⟨t,w,wj,vj⟩ := b.site
  have h : (L.sum D W-L.sum D U)%L.modulus=(L.sum D W-L.sum D V)%L.modulus := by
    unfold check at same
    rw [Int.sub_emod,Int.sub_emod (L.sum D W) (L.sum D V),same]
  rw [sum_diff a.off,sum_diff b.off,wi,ui,wj,vj] at h
  obtain ⟨z,p,q⟩ := same_letter (L:=L) (d:=D i) (e:=D j)
    (s:=s) (u:=u) (t:=t) (w:=w) (x:=x) (y:=y) h
  exact unique i j z (wi ▸ p) (wj ▸ q)

theorem singleton (L : Labels α) (d : α → Hue) (x : α) : L.delta d [] x []=L.label x := by
  rcases (by decide : ∀ i : Hue, i=0 ∨ i=1 ∨ i=2) (d x) with a|a|a <;>
    simp [delta,weight,columns,head,total,exempt,a,L.nz]

end
end Barrier.Gap.Labels

