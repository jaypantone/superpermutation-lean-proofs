import Triad.SlotSize

/-! A local domain for the finite encoder. All cuts of all
journeys on the chosen free data belong to this domain. -/
namespace Barrier
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical

namespace Badge
variable {K : Arity} {c : Config}
def genuine (K : Arity) (c : Config) (X : Badge) :=
  (∃ p, Proper K c.H p ∧ X.place=p.source ∧ X.sign=firstSig p K X.light) ∨
  (∃ i, i≤length c.k ∧ X.place=pos c i ∧ X.sign=c.mark i X.clock (c.signal X.light))

structure Good (A : Stock K c) (X : Badge) : Prop where
  time : X.time<64
  B : X.B∈A.phases
  clock : X.clock<c.A^c.k
  light : X.light∈A.lights
  file : X.log.R∈A.files
  place : genuine K c X
  copies : localPage c.H X.place.level X.log.page

end Badge

namespace Rig.Journey
variable {α U : Type} {s t : ℕ} {R : Rig α U s t} {K : Arity} {c : Config}
  {a : Setup R.static c} {n i j h k : ℕ} {p : Job} {l : Triad.Site s t}
  {x y : R.StateAt} {f : Log} {v : ℕ → Virtual R.State Entry}
  {J Q : Journey R K c a}

variable (J : Journey R K c a) (A : Stock K c)
  (d : J.start.free∈A.free) (r : c.K=K c.H)
include d r

theorem main_good (e : i<J.n+1) : Badge.Good A (J.cut i) := by
  obtain ⟨_,b,x,w,y⟩ := A.mem.mp ((J.stored A e.le).mpr d)
  have v := J.file e.le r
  rw [J.before e] at v
  rw [J.before e]
  have l := J.atHead e
  refine ⟨Nat.mod_lt _ (by decide),b,x,w,?_,.inl ⟨J.f i,J.tree.tree.1.proper e,rfl,rfl⟩,l⟩
  exact (localPage.physical l A (J.head i).time).mp (v ▸ y)

theorem extra_good (e : i≤length c.k) : Badge.Good A (J.extra i) := by
  obtain ⟨_,b,x,w,y⟩ := A.mem.mp (J.atFinal A d e)
  have l := J.atExtra i
  have v := J.end_file e r
  refine ⟨Nat.mod_lt _ (by decide),b,x,w,?_,.inr ⟨i,e,rfl,rfl⟩,l⟩
  exact (localPage.physical l A (J.extra i).time).mp (v ▸ y)

theorem good (e : i≤J.size) : Badge.Good A (J.cut i) := by
  by_cases h : i<J.n+1
  · exact J.main_good A d r h
  let j := i-(J.n+1)
  have k : i=J.n+1+j := by unfold j;omega
  have t : j≤length c.k := by unfold size at e;omega
  rw [k,J.final_jobs]
  exact J.extra_good A d r t

end Rig.Journey
end
end Barrier

