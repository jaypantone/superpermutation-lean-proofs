import Arrow.Cutoff

namespace Arrow
open Sweep.Grid Finset
variable {b d h m j : ℕ} {x y : Profile}
abbrev Table := ℕ → ℕ → ℤ

def sig (b d h : ℕ) (A : Table) (s : ℕ) : Code b d :=
  ∑ i ∈ range h, A s i • (trace b d (i+1) - trace b d i)

def sketch (b d h : ℕ) (A : Table) : Code b d :=
  sig b d h A 0 - sig b d h A 1 + sig b d h A 2

def mass (h : ℕ) (A : Table) (s : ℕ) := ∑ i ∈ range h, A s i

def level (x : Profile) : Table := fun s t => delta t (x.lane s)

theorem sig_diff (b d h : ℕ) (A B : Table) (s : ℕ) :
    sig b d h (fun i j => A i j - B i j) s = sig b d h A s - sig b d h B s := by
  simp only [sig,sub_smul,sum_sub_distrib]

theorem sketch_diff (b d h : ℕ) (A B : Table) :
    sketch b d h (fun i j => A i j - B i j) = sketch b d h A - sketch b d h B := by
  unfold sketch; simp only [sig_diff]; abel

theorem mass_diff (h : ℕ) (A B : Table) (s : ℕ) :
    mass h (fun i j => A i j - B i j) s = mass h A s - mass h B s := by
  simp [mass,sum_sub_distrib]

theorem first_sites (n : ℕ) (small : n≤h) :
    (range h).filter (fun t => t<n) = range n := by
  ext t; simp; omega

theorem mass_level (cx : Fit h x) (s : ℕ) : mass h (level x) s = (x.lane s:ℤ) := by
  simp only [mass,level,delta,←sum_filter, first_sites _ (cx.lane s)]
  simp

theorem sig_level (b d : ℕ) (cx : Fit h x) (s : ℕ) :
    sig b d h (level x) s = trace b d (x.lane s) - trace b d 0 := by
  simp only [sig,level,delta,ite_smul,zero_smul,one_smul,←sum_filter,first_sites _ (cx.lane s)]
  exact sum_range_sub (trace b d) _

theorem sketch_level (b d : ℕ) (cx : Fit h x) :
    sketch b d h (level x) = Trace b d x - trace b d 0 := by
  simp only [sketch,sig_level b d cx,lane0,lane1,lane2,Trace]
  abel

def SameOff (h m j : ℕ) (A B : Table) :=
  ∀ s, s<3 → ∀ t, t<h → (s≠m ∨ t≠j) → A s t=B s t

private theorem spike {A B : Table} (b d : ℕ) (jh : j<h)
    (agree : SameOff h m j A B) (s : ℕ) (hs : s<3) :
    sig b d h A s - sig b d h B s =
      (A s j-B s j) • (trace b d (j+1)-trace b d j) := by
  rw [←sig_diff,sig]
  apply sum_eq_single j
  · intro t th tj
    rw [agree s hs t (mem_range.mp th) (.inr tj),sub_self,zero_smul]
  · exact fun no => (no (mem_range.mpr jh)).elim

theorem profile_signal {A B : Table} (jh : j<h) (cx : Fit h x) (cy : Fit h y)
    (eq : sketch b d h A = 0)
    (diff : B=fun s t => level x s t-level y s t)
    (agree : SameOff h m j B A) : Coded b d j x y := by
  refine ⟨(B 0 j-A 0 j) - (B 1 j-A 1 j) + (B 2 j-A 2 j),?_⟩
  have left : sketch b d h B - sketch b d h A = Trace b d x - Trace b d y := by
    rw [eq,diff,sketch_diff,sketch_level b d cx,sketch_level b d cy]; abel
  rw [←left,add_smul,sub_smul,←spike b d jh agree 0 (by decide),
      ←spike b d jh agree 1 (by decide),←spike b d jh agree 2 (by decide)]
  unfold sketch; abel

theorem profile_count {A B : Table} (cx : Fit h x) (cy : Fit h y)
    (eq : ∀ s, s<3 → (7:ℤ) ∣ mass h A s)
    (diff : B=fun s t => level x s t-level y s t)
    (agree : SameOff h m j B A) : Counted m x y := by
  intro s hs sm i k
  have e : mass h B s = mass h A s :=
    sum_congr rfl (fun t ht => agree s hs t (mem_range.mp ht) (.inl sm))
  rw [diff,mass_diff,mass_level cx,mass_level cy] at e
  have q := eq s hs; rw [←e] at q
  omega

theorem recover {A : Table} {c : ℤ} (hb : 0<b) (size : h < b^d) (jh : j<h) (big : 4≤h)
    (cx : Legal h x) (cy : Legal h y)
    (rim : Rim h m j c x y) (eq : sketch b d h A = 0)
    (counts : ∀ s, s<3 → (7:ℤ) ∣ mass h A s)
    (form : ∀ s, s<3 → ∀ t, t<h → (s≠m ∨ t≠j) →
      A s t=c+delta t (x.lane s)-delta t (y.lane s)) :
    ∀ s, s<3 → ∀ t, t<h → (s≠m ∨ t≠j) → A s t=0 := by
  by_cases nz : c≠0
  · exact fun s hs t ht ne => (form s hs t ht ne).trans (steady big rim nz s hs t ht ne)
  obtain rfl : c=0 := not_ne_iff.mp nz
  let B := fun s t => level x s t-level y s t
  have e : SameOff h m j B A := by
    intro s hs t ht ne
    rw [form s hs t ht ne,zero_add]; rfl
  have signal := profile_signal jh cx.1 cy.1 eq rfl e
  have count := profile_count cx.1 cy.1 counts rfl e
  have f := cutoff hb size jh big cx cy count signal rim
  intro s hs t ht ne
  rw [form s hs t ht ne,zero_add,f s hs t ht ne,sub_self]
end Arrow
