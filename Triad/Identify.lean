import Triad.LightCheck
import Triad.Scan
import Triad.NoOverlap

/-! Binding the header and path checks to the recovered schedule.
Both initial times and the two current job numbers are allowed to
differ. The actual barrier of the second source is not equated with
that of the first. -/
namespace Barrier.Device
noncomputable section
open Timeline Timeline.Job Ledger Marker
universe u v w
variable {W : Type u} {C : Type v} {A : Type w} {D : Device W C A}
  {H : ℕ} {K : Arity} {n m q j h t time time' : ℕ} {f g : ℕ → Job}
  {v z : ℕ → Virtual W Entry} {a b : ℕ → C} {d : Demand}
  {x y : W} {p u : Job}

theorem Rotation.transfer (r : D.Rotation u t x y) (e : p.box t=u.box t) :
    D.Rotation p t x y := by
  have l : p.d=u.d := congrArg Box.level e
  refine ⟨?_,?_,r.lower,?_⟩
  · rw [e]
    exact r.away
  · rw [e]
    exact r.update
  rw [l]
  exact r.light

structure Identifies (p r u : Job) (H : ℕ) (K : Arity) (t T U : ℕ) : Prop where
  legal : Legal K H u
  lo : u.d ≤ t
  hi : t ≤ H
  mark : ∃ (enc : Phase → Stream → Signature → Stream) (x y : Tag Signature)
      (old new : Stream) (l k : Trit) (time : ℕ) (L R : Lights) (M N : Trit),
    Mark enc x y p r u old new l k time ∧
    x.face.time%64=U%64 ∧ y.face.time%64=(T+1)%64 ∧
    x.value.lamp=reads r.source K L ∧ M + onPath r.source H L=0 ∧
    N + onPath p.target H R=0 ∧ R=raised L (whereAt u t) ∧
    N=M-1+correction u.op l

theorem Identifies.verified {r : Job} (e : Identifies p r u H K t time time')
    (a : Legal K H p) : r.source=p.source ∧ p.box t=u.box t ∧ time%64=time'%64 := by
  obtain ⟨_,x,y,_,_,_,_,tk,_,_,_,_,h,tx,ty,stamp,pre,post,up,change⟩ := e.mark
  have l : x.face.time%64=tk%64 := congrArg Prod.fst h.motion.headers.1
  have k : y.face.time%64=(tk+1)%64 := congrArg Prod.fst h.motion.headers.2
  have i := h.located a e.legal stamp pre post up change
  exact ⟨i.1,i.2,by omega⟩

theorem identify (V : D.Trace H f time v K n a) (Z : D.Trace H g time' z K m b)
    (F : Script K H n f) (G : Script K H m g) (qn : q<n) (jm : j<m)
    (ct : time<64) (ct' : time'<64)
    (actual : (D.layout H f).At q (a q) h (v q).raw (v (q+1)).raw)
    (other : D.Rotation u t (z j).raw (v (q+1)).raw)
    (idt : Identifies (f q) (g j) u H K t (time+q) (time'+j)) :
    q=j ∧ time=time' ∧ D.Rotation (f q) t (z j).raw (v (q+1)).raw ∧
    (D.layout H f).Cut q (z j).raw := by
  obtain ⟨place,box,tick⟩ := idt.verified (F.legal _ qn)
  have rot := other.transfer box
  have cut := preserved V.walk qn (V.step _ qn).1 (V.law.rotation actual.chosen) rot
  have pos := position V.law F G qn jm cut (Z.step _ jm).1 place.symm
  exact ⟨pos,by omega,rot,cut⟩

/-- Full input to the detector/decoder comparison from the markers.
The site may be legal yet unmatched, at any of the physical heights. -/
theorem identified_challenge (V : D.Trace H f time v K n a) (Z : D.Trace H g time' z K m b)
    (F : Script K H n f) (G : Script K H m g) (qn : q<n) (jm : j<m)
    (ct : time<64) (ct' : time'<64) (gx : D.guess=guide K H) (cx : D.Causal)
    (actual : (D.layout H f).At q (a q) h (v q).raw (v (q+1)).raw)
    (other : D.Rotation u t (z j).raw (v (q+1)).raw)
    (idt : Identifies (f q) (g j) u H K t (time+q) (time'+j))
    (paid : Apply (time'+j) (D.spool H g time' z j) (D.spool H f time v (q+1)) d) :
    q=j ∧ time=time' ∧ D.Challenge H K time n m q h t f g v z a b d := by
  obtain ⟨pos,e,rot,cut⟩ := identify V Z F G qn jm ct ct' actual other idt
  subst j
  subst time'
  have box := (idt.verified (F.legal _ qn)).2.1
  have level : (f q).d=u.d := congrArg Box.level box
  exact ⟨rfl,rfl,V,Z,qn,jm,gx,read_prefix V.law gx cx F G qn jm cut (Z.step _ jm).1,
    actual,rot,level.symm ▸ idt.lo,idt.hi,paid⟩

end
end Barrier.Device

