import Sweep.Lift

/-! A prefix is described by the number of updates in each of three
residue classes. First reduce equal endpoint data to a comparison in one
order. Then a single grid checksum identifies the edge at the erasure. -/
namespace Arrow
open Sweep.Grid
variable {b d h m j : ℕ}

structure Profile where
  a : ℕ
  b : ℕ
  c : ℕ

def Profile.lane (x : Profile) (s : ℕ) := if s=0 then x.a else if s=1 then x.b else x.c
@[simp] theorem lane0 (x : Profile) : x.lane 0=x.a := rfl
@[simp] theorem lane1 (x : Profile) : x.lane 1=x.b := rfl
@[simp] theorem lane2 (x : Profile) : x.lane 2=x.c := rfl

def Fit (h : ℕ) (x : Profile) := x.a ≤ h ∧ x.b ≤ h ∧ x.c ≤ h
def Slow (x : Profile) := x.c ≤ x.b ∧ x.b ≤ x.a ∧ x.a ≤ x.c+1
def Fast (h : ℕ) (x : Profile) :=
  (x.a=0 ∧ x.b=0) ∨ (x.b=0 ∧ x.c=h) ∨ (x.a=h ∧ x.c=h)
def Legal (h : ℕ) (x : Profile) := Fit h x ∧ (Slow x ∨ Fast h x)

def delta (t a : ℕ) : ℤ := if t<a then 1 else 0
def Far (h m j : ℕ) (x y : Profile) : Prop :=
  ∀ s, s<3 → ∀ t, t<h → (s≠m ∨ t≠j) → delta t (x.lane s) = delta t (y.lane s)
def Rim (h m j : ℕ) (c : ℤ) (x y : Profile) : Prop :=
  ∀ s, s<3 → ∀ t, t<h → (t<2 ∨ h≤t+2) → (s≠m ∨ t≠j) →
    c + delta t (x.lane s) - delta t (y.lane s) = 0

variable {x y : Profile} {c : ℤ}

theorem Fit.lane (ok : Fit h x) (s : ℕ) : x.lane s≤h := by
  unfold Fit at ok
  unfold Profile.lane; split_ifs <;> omega

private theorem rim_ends (big : 4≤h) (m j s : ℕ) (i : ℕ) (hi : i<h)
    (far : s≠m ∨ i≠j) : ∃ u v : ℕ,
      u ≤ i ∧ i ≤ v ∧ v < h ∧ u < 2 ∧ h ≤ v+2 ∧ (s≠m ∨ u≠j) ∧ (s≠m ∨ v≠j) := by
  refine ⟨if s=m ∧ j=0 then 1 else 0,if s=m ∧ j=h-1 then h-2 else h-1,?_⟩
  split_ifs <;> omega

theorem steady (big : 4≤h) (rim : Rim h m j c x y) (nz : c≠0) :
    ∀ s, s<3 → ∀ t, t<h → (s≠m ∨ t≠j) → c+delta t (x.lane s)-delta t (y.lane s)=0 := by
  intro s hs t ht ne
  obtain ⟨u,v,l,r,vh,ue,ve,un,vn⟩ := rim_ends big m j s t ht ne
  have a := rim s hs u (by omega) (.inl ue) un
  have z := rim s hs v vh (.inr ve) vn
  simp only [delta] at a z ⊢
  split_ifs at * <;> omega

theorem Rim.symm (r : Rim h m j 0 x y) : Rim h m j 0 y x := by
  intro s hs t ht e a; have := r s hs t ht e a; omega

theorem flat (big : 4≤h) (cx : Fit h x) (cy : Fit h y)
    (rim : Rim h m j 0 x y) (s : ℕ) (hs : s<3)
    (touch : x.lane s=0 ∨ x.lane s=h ∨ y.lane s=0 ∨ y.lane s=h)
    (t : ℕ) (ht : t<h) (ne : s≠m ∨ t≠j) :
    delta t (x.lane s) = delta t (y.lane s) := by
  obtain ⟨u,v,l,r,vh,ue,ve,un,vn⟩ := rim_ends big m j s t ht ne
  have a := rim s hs u (by omega) (.inl ue) un
  have z := rim s hs v vh (.inr ve) vn
  have := cx.lane s; have := cy.lane s
  simp only [delta] at a z ⊢
  split_ifs at * <;> omega

private theorem eq_first (big : 4≤h) (rim : Rim h m j 0 x y)
    (s : ℕ) (hs : s<3) (sm : s≠m) (u : y.lane s=0) : x.lane s=0 := by
  have r := rim s hs 0 (by omega) (.inl (by omega)) (.inl sm)
  simp only [u,delta] at r
  split_ifs at * <;> omega

private theorem eq_end (big : 4≤h) (rim : Rim h m j 0 x y)
    (s : ℕ) (hs : s<3) (sm : s≠m) :
    (x.lane s=h → h≤y.lane s) ∧ (y.lane s=h → h≤x.lane s) ∧
    (x.lane s=h-1 → y.lane s=h-1) := by
  have r := rim s hs (h-1) (by omega) (.inr (by omega)) (.inl sm)
  have t := rim s hs (h-2) (by omega) (.inr (by omega)) (.inl sm)
  unfold delta at r t
  split_ifs at * <;> omega

theorem mixed (big : 4≤h) (cx : Fit h x) (cy : Fit h y)
    (rim : Rim h m j 0 x y) (fx : Slow x) (fy : Fast h y) : Far h m j x y := by
  have edge (s : ℕ) (hs : s<3) :
      (y.lane s=0 → x.lane s≤1) ∧ (y.lane s=h → h≤x.lane s+1) := by
    let u : ℕ := if j=0 then 1 else 0
    let v : ℕ := if j=h-1 then h-2 else h-1
    have lo : u<2 ∧ u≠j := by dsimp [u]; split <;> omega
    have hi : v<h ∧ h≤v+2 ∧ v≠j := by dsimp [v]; split <;> omega
    have a := rim s hs u (by omega) (.inl lo.1) (.inr lo.2)
    have z := rim s hs v hi.1 (.inr hi.2.1) (.inr hi.2.2)
    unfold delta at a z
    split_ifs at * <;> omega
  have a := edge 0 (by decide); have e := edge 1 (by decide); have f := edge 2 (by decide)
  simp only [lane0,lane1,lane2] at a e f
  unfold Slow at fx; unfold Fast at fy
  rcases fy with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
  · have z : x.c=0 := by
      by_cases n : 0≠m
      · have u : x.a=0 := eq_first big rim 0 (by decide) n p
        omega
      · have u : x.b=0 := eq_first big rim 1 (by decide) (by omega) q
        omega
    intro s hs t ht ne
    refine flat big cx cy rim s hs ?_ t ht ne
    unfold Profile.lane; split_ifs <;> omega
  · omega
  · intro s hs t ht ne
    by_cases se : s=1
    · subst s
      by_cases exactB : x.b=h
      · exact flat big cx cy rim 1 hs (.inr (.inl exactB)) t ht ne
      have sm : 1≠m := by
        intro em
        have w : h≤x.c := (eq_end big rim 2 (by decide) (by omega)).2.1 q
        unfold Fit at cx; omega
      have endB := eq_end big rim 1 hs sm
      simp only [lane1] at endB ⊢
      unfold Fit at cx
      rw [endB.2.2 (by omega),show x.b=h-1 by omega]
    refine flat big cx cy rim s hs ?_ t ht ne
    unfold Profile.lane; split_ifs <;> omega

theorem Far.symm (ok : Far h m j x y) : Far h m j y x :=
  fun s hs t ht ne => (ok s hs t ht ne).symm

end Arrow
