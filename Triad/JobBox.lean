import Triad.Calibrate

/-! Two assignments of the same physical box increment exactly the
same lamp. The hypothetical spin may be specified by the job written
on the physical section, before the two true histories are identified. -/
namespace Barrier.Kit
noncomputable section
open Timeline Timeline.Job Marker Ledger Circle Triad

variable {α U D : Type*} {s w : ℕ} {P : Kit α U D s w} {K : Arity} {H : ℕ}
  {p r u : Job} {t : ℕ} {x y : P.State} {j : Site s w} {c : U}

theorem which_equal (eq : p.box t=u.box t) : which p t=which u t := by
  have d : p.d=u.d := congrArg Box.level eq
  have e (i : ℕ) (l : max (u.d+1) t ≤ i) : p.addr i=u.addr i := by
    have v := congrFun (congrArg Box.address eq) i
    have a : t≤ i ∧ p.d≤ i := by omega
    have b : t≤ i ∧ u.d≤ i := by omega
    simpa only [Job.box,ite_eq_left a,ite_eq_left b] using v
  unfold which lamp
  rw [d]
  congr 1
  funext i
  split
  · next a => exact e _ a
  · rfl

theorem Spin.relabel (m : Spin P u t c j x y) (eq : p.box t=u.box t) :
    Spin P p t c j x y := by
  obtain ⟨a,d,h⟩ := m
  exact ⟨by rw [eq]; exact a,d,by rw [eq,which_equal eq]; exact h⟩

theorem Spin.lights (m : Spin P u t c j x y) (lo : u.d≤t) :
    y.val.light=raised x.val.light (whereAt u t) := by
  rw [m.turn,← where_eq lo]
  rfl

theorem Spin.unlit (m : Spin P u t c j x y) :
    ∀ i : Lamp, i.height≤u.d → x.val.light i=y.val.light i := by
  intro i d
  have ne : i≠which u t := by
    intro e
    have h : i.height = max (u.d+1) t := congrArg Lamp.height e
    omega
  simp only [m.turn,Stack.turn,raised,ite_eq_right ne]

structure Marked (P : Kit α U D s w) (assign : Box → Ticket → U)
    (p r u : Job) (K : Arity) (H t T T' : ℕ) (x y : P.State)
    (c : U) (d : Demand) (hidden : Latent) : Prop where
  legal : Legal K H u
  lo : u.d≤t
  hi : t≤H
  present : ∃ (enc : Phase → Stream → Signature → Stream) (a b : Marker.Tag Signature)
      (old new : Stream) (l k : Trit) (tick : ℕ) (M N : Trit),
    Mark enc a b p r u old new l k tick ∧
    a.face.time%64=T'%64 ∧ b.face.time%64=(T+1)%64 ∧ a.hidden=hidden ∧
    a.value=firstSig r K x.val.light ∧ b.value=lastSig p K y.val.light ∧
    M + onPath r.source H x.val.light=0 ∧ N + onPath p.target H y.val.light=0 ∧
    N=M-1+correction u.op l ∧ c=assign (u.box t) (proposed tick u old new l k d)

variable {assign : Box → Ticket → U} {d : Demand} {T T' : ℕ} {hidden : Latent}

theorem Marked.identifies (m : Marked P assign p r u K H t T T' x y c d hidden)
    (e : Spin P u t c j x y) :
    Device.Identifies p r u H K t T T' := by
  obtain ⟨enc,a,b,old,new,l,k,tick,M,N,h,atA,atB,_,av,_,pre,post,v,_⟩ := m.present
  refine ⟨m.legal,m.lo,m.hi,enc,a,b,old,new,l,k,tick,x.val.light,y.val.light,M,N,
    h,atA,atB,?_,pre,post,e.lights m.lo,v⟩
  rw [av]
  rfl

theorem Marked.used (m : Marked P assign p r u K H t T T' x y c d hidden)
    (e : Spin P u t c j x y) (a : Legal K H p) (eq : p.bare=r.bare) {bill : Demand}
    (pay : EquivalentPayment T' d bill) :
    c=assign (r.box t) (wanted T' r K hidden x.val.light bill) := by
  have box := ((m.identifies e).verified a).2.1
  have rbox : p.box t=r.box t := by have := congrArg (fun z : Job => z.box t) eq; exact this
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,atA,_,copy,av,bv,_,_,_,sec⟩ := m.present
  have v := h.ticket a m.legal eq T' atA av bv (e.relabel box).unlit pay
  rw [sec,v,copy,← box,rbox]

end
end Barrier.Kit

