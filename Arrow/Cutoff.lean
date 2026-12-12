import Arrow.Profiles

/-! The common grid signal for both orders is one point (with a known
sign and origin). Three short counters distinguish the lanes. -/
namespace Arrow
open Sweep.Grid
variable {b d h m j : ℕ} {x y : Profile}

def Trace (b d : ℕ) (x : Profile) : Code b d :=
  trace b d x.a - trace b d x.b + trace b d x.c

def Coded (b d j : ℕ) (x y : Profile) : Prop := ∃ w : ℤ,
    Trace b d x - Trace b d y = w • (trace b d (j+1) - trace b d j)

def Counted (m : ℕ) (x y : Profile) : Prop :=
  ∀ s, s<3 → s≠m → x.lane s≤y.lane s+4 → y.lane s≤x.lane s+4 → x.lane s=y.lane s

def Next (j u v : ℕ) : Prop :=
  v=u ∨ v=j+1 ∧ u=j ∨ v=j ∧ u=j+1

def val (x : Profile) := x.a-x.b+x.c

theorem collapse (b d : ℕ) (s : Slow x) : Trace b d x = trace b d (val x) := by
  unfold Slow at s
  rcases (show x.a=x.b ∨ x.b=x.c by omega) with e|e
  · simp [Trace,val,e]
  · rw [Trace,show val x=x.a by unfold val; omega,e]; abel

private theorem apart (s : Slow x) (t : Slow y) (code : Next j (val x) (val y))
    (cnt : Counted m x y) (u : ℕ) (hu : u<3) :
    x.lane u=y.lane u ∨ (u=m ∧ Next j (x.lane u) (y.lane u)) := by
  have a := cnt 0 (by decide); have z := cnt 1 (by decide); have c := cnt 2 (by decide)
  simp only [lane0,lane1,lane2] at a z c
  unfold Slow at s t
  unfold Next val at code
  interval_cases u <;> simp only [lane0,lane1,lane2,Next] <;> omega

private theorem next_far (n : ∀ s, s<3 →
    x.lane s=y.lane s ∨ (s=m ∧ Next j (x.lane s) (y.lane s))) :
    Far h m j x y := by
  intro s hs i hi ne
  rcases n s hs with eq|⟨eq,u⟩
  · rw [eq]
  unfold Next at u
  unfold delta; split_ifs <;> omega

theorem slow_far (hb : 0<b) (size : h < b^d) (jh : j<h)
    (cx : Fit h x) (cy : Fit h y) (sx : Slow x) (sy : Slow y)
    (cnt : Counted m x y) (code : Coded b d j x y) : Far h m j x y := by
  obtain ⟨w,eq⟩ := code
  rw [collapse b d sx,collapse b d sy] at eq
  have xh : val x < b^d := by unfold val; unfold Fit at cx; unfold Slow at sx; omega
  have yh : val y < b^d := by unfold val; unfold Fit at cy; unfold Slow at sy; omega
  have e : Next j (val x) (val y) := recover hb yh xh (by omega) w eq
  exact next_far (apart sx sy e cnt)

private theorem single_far (cx : Fit h x) (cy : Fit h y) (cnt : Counted m x y)
    (s : ℕ) (lo : s<3) (e : Next j (x.lane s) (y.lane s))
    (fixed : ∀ u, u<3 → u≠s → x.lane u=y.lane u) : Far h m j x y := by
  apply next_far
  intro u hu
  by_cases su : u=s
  · subst u
    by_cases sm : s=m
    · exact .inr ⟨sm,e⟩
    · unfold Next at e
      exact .inl (cnt s lo sm (by omega) (by omega))
  exact .inl (fixed u hu su)

private theorem fast_far (hb : 0<b) (size : h < b^d) (jh : j<h) (big : 4≤h)
    (cx : Fit h x) (cy : Fit h y) (sx : Fast h x) (sy : Fast h y)
    (cnt : Counted m x y) (code : Coded b d j x y) (rim : Rim h m j 0 x y) :
    Far h m j x y := by
  obtain ⟨w,eq⟩ := code
  have left (xa : x.a=0) (xb : x.b=0) (ya : y.a=0) (yb : y.b=0) : Far h m j x y := by
    simp only [Trace,xa,xb,ya,yb,sub_self,zero_add] at eq
    have u : Next j x.c y.c :=
      recover hb (cy.2.2.trans_lt size) (cx.2.2.trans_lt size) (by omega) w eq
    exact single_far cx cy cnt 2 (by decide) u (by
      intro s hs ne; unfold Profile.lane; split_ifs <;> omega)
  have right (xa : x.a=h) (xc : x.c=h) (ya : y.a=h) (yc : y.c=h) : Far h m j x y := by
    have key : trace b d x.b - trace b d y.b =
        -w • (trace b d (j+1)-trace b d j) := by
      simp only [Trace,xa,xc,ya,yc] at eq
      rw [neg_smul,←eq]; abel
    have u : Next j x.b y.b :=
      recover hb (cy.2.1.trans_lt size) (cx.2.1.trans_lt size) (by omega) (-w) key
    exact single_far cx cy cnt 1 (by decide) u (by
      intro s hs ne; unfold Profile.lane; split_ifs <;> omega)
  have middle (xb : x.b=0) (xc : x.c=h) (yb : y.b=0) (yc : y.c=h) : Far h m j x y := by
    have key : trace b d x.a - trace b d y.a =
        w • (trace b d (j+1)-trace b d j) := by
      simp only [Trace,xb,xc,yb,yc] at eq
      rw [←eq]; abel
    have u : Next j x.a y.a :=
      recover hb (cy.1.trans_lt size) (cx.1.trans_lt size) (by omega) w key
    exact single_far cx cy cnt 0 (by decide) u (by
      intro s hs ne; unfold Profile.lane; split_ifs <;> omega)
  rcases sx with ⟨xa,xb⟩|⟨xb,xc⟩|⟨xa,xc⟩ <;>
    rcases sy with ⟨ya,yb⟩|⟨yb,yc⟩|⟨ya,yc⟩
  · exact left xa xb ya yb
  all_goals try exact middle xb xc yb yc
  all_goals try exact right xa xc ya yc
  all_goals
    intro s hs t ht ne
    refine flat big cx cy rim s hs ?_ t ht ne
    unfold Profile.lane; split_ifs <;> omega

theorem cutoff (hb : 0<b) (size : h < b^d) (jh : j<h) (big : 4≤h)
    (cx : Legal h x) (cy : Legal h y)
    (cnt : Counted m x y) (code : Coded b d j x y) (rim : Rim h m j 0 x y) :
    Far h m j x y := by
  obtain ⟨fitX,sx|fx⟩ := cx <;> obtain ⟨fitY,sy|fy⟩ := cy
  · exact slow_far hb size jh fitX fitY sx sy cnt code
  · exact mixed big fitX fitY rim sx fy
  · exact (mixed big fitY fitX rim.symm sy fx).symm
  · exact fast_far hb size jh big fitX fitY fx fy cnt code rim
end Arrow
