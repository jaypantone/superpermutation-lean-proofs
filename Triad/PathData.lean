import Triad.FreeData

/-! The counter stays below its period even between carries.
Free data constraints propagate along any complete journey. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical

theorem Clock.bounded {x A k i : ℕ} (p : 0<A) (u : x<A^k) (b : i≤length k) :
    boundary A i x<A^k := by
  let j := (i-3)/2
  have w : j≤k := by unfold j; unfold length at b;omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le w
  have eq : A^k=A^d*A^j := by rw [e,pow_add,mul_comm]
  rw [boundary,accumulated p]
  rw [eq] at u ⊢
  have h := Nat.pow_pos (n:=j) p
  rw [← Nat.div_lt_iff_lt_mul h,Clock.high h]
  exact (Nat.div_lt_iff_lt_mul h).mpr u

namespace Rig.Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Triad.Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

variable (J : Journey R K c a) (A : Stock K c)

def branchData (i : ℕ) : FreeData :=
  (J.start.time,J.start.B,J.start.clock,(J.v i).raw.val.light,(J.v i).R)

theorem colors (l : i≤J.n+1) :
    (J.v i).raw.val.light∈A.lights ↔ J.start.raw.val.light∈A.lights := by
  induction i with
  | zero => rw [J.tree.start];exact Iff.rfl
  | succ i ih =>
    obtain ⟨h,_,m⟩ := J.find l
    rw [m.lights,A.lit _ m.proper h m.lo m.hi]
    exact ih (by omega)

theorem files (l : i≤J.n+1) :
    (J.v i).R∈A.files ↔ J.start.R∈A.files := by
  induction i with
  | zero => rw [J.tree.start];exact Iff.rfl
  | succ i ih =>
    have h := J.tree.tree.1.legal i l
    rw [J.trace.record l]
    refine (A.edit _ _ h.level ((h.first.trans h.last).trans h.high) _ _).trans (ih (by omega))

theorem stored (l : i≤J.n+1) : J.branchData i∈A.free ↔ J.start.free∈A.free := by
  simp only [A.mem,branchData,Frame.free,J.colors A l,J.files A l]

theorem atFinal (p : J.start.free∈A.free) (l : i≤length c.k) :
    (J.endgame i).free∈A.free := by
  obtain ⟨hid,file,time,clk,light,_⟩ := (J.run l).data
  rw [A.mem,Frame.free]
  simp only [hid,file,time,clk,light,mid,midway]
  obtain ⟨_,h,q,t,w⟩ := (A.mem.mp p)
  exact ⟨Nat.mod_lt _ (by decide),h,Clock.bounded c.pos q l,(J.colors A le_rfl).mpr t,
    (J.files A le_rfl).mpr w⟩

theorem finish_mem (p : J.start.free∈A.free) : J.finish.free∈A.free := by
  have e := A.mem.mp (J.atFinal A p le_rfl)
  exact A.mem.mpr ⟨Nat.mod_lt _ (by decide),e.2⟩

end Rig.Journey
end
end Barrier

