import Triad.Rig

/-! Disjointness for histories with independent scripts, initial clocks
and latent values. The hypotheses refer only to calibrated physical
rotations, markers, and the neighboring turns in the two runs. -/
namespace Barrier.Rig
noncomputable section
open Timeline Timeline.Job Marker Ledger Triad Circle
variable {α U : Type*} {s w : ℕ} (R : Rig α U s w)

structure Printed (p r u : Job) (K : Arity) (H t T T' : ℕ) (x y : R.State)
    (c : U) (d : Demand) (B C : Latent) : Prop where
  legal : Legal K H u
  lo : u.d≤t
  hi : t≤H
  present : ∃ (enc : Phase → Stream → Signature → Stream) (a b : Marker.Tag Signature)
      (old new : Stream) (l k : Trit) (tick : ℕ) (M N : Trit),
    Mark enc a b p r u old new l k tick ∧
    a.face.time%64=T'%64 ∧ b.face.time%64=(T+1)%64 ∧ a.hidden=C ∧ b.hidden=B ∧
    a.value=firstSig r K x.val.light ∧ b.value=lastSig p K y.val.light ∧
    M + onPath r.source H x.val.light=0 ∧ N + onPath p.target H y.val.light=0 ∧
    N=M-1+correction u.op l ∧ c=R.assign (u.box t) (proposed tick u old new l k d)

variable {R} {K : Arity} {H : ℕ} {p r u : Job} {x y : R.State}
  {f g : ℕ → Job} {n m T T' q o h k t : ℕ} {v z : ℕ → Virtual R.State Entry}
  {i j l : Site s w} {d : Demand} {a b : ℕ → Ticket} {c : U} {B C : Latent}

theorem Printed.copies (e : R.Printed p r u K H t T T' x y c d B C) :
    B=C ∧ Kit.Marked R.static R.assign p r u K H t T T' x y c d C := by
  obtain ⟨enc,a,b,old,new,l,k,tick,M,N,h,atA,atB,hA,hB,data⟩ := e.present
  exact ⟨hB.symm.trans ((h.motion.latent h.inject).symm.trans hA),
    e.legal,e.lo,e.hi,enc,a,b,old,new,l,k,tick,M,N,h,atA,atB,hA,data⟩

theorem same_spool (f g : ℕ → Job) (K : Arity) (H T : ℕ) (B : Latent)
    (z : ℕ → Virtual R.State Entry) (q : ℕ) :
    (R.active K g T B H).spool H g T z q = (R.active K f T B H).spool H g T z q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Device.spool,Device.spool,ih]; rfl

theorem different (F : Floor U s w)
    (V : (R.active K f T B H).Trace H f T v K n a)
    (Z : (R.active K g T' C H).Trace H g T' z K m b)
    (A : Script K H n f) (G : Script K H m g)
    (qn : q<n) (om : o<m) (ct : T<64) (ct' : T'<64)
    (displays : R.static.Displayed F (f q) H)
    (incoming : ((R.active K f T B H).layout H f).At q (a q) h (v q).raw (v (q+1)).raw)
    (back : R.static.Takes (f q) (a q) h l (v q).raw (v (q+1)).raw)
    (outgoing : ((R.active K g T' C H).layout H g).At o (b o) k (z o).raw (z (o+1)).raw)
    (out : R.static.Takes (g o) (b o) k j (z o).raw (z (o+1)).raw)
    (alt : Kit.Spin R.static u t c i (z o).raw (v (q+1)).raw)
    (marks : R.Printed (f q) (g o) u K H t (T+q) (T'+o)
      (z o).raw (v (q+1)).raw c d B C)
    (paid : Apply (T'+o) ((R.active K g T' C H).spool H g T' z o)
      ((R.active K f T B H).spool H f T v (q+1)) d)
    (ax by' : ℕ) (prev : F.toArena.Prev g o ax) (post : F.toArena.NextSite f n q by')
    (rowX : Visits ax (R.static.coordinate F (g o) (b o) k j) ⟨F.spot (u.box t) c i,2⟩)
    (rowY : Visits (R.static.coordinate F (f q) (a q) h l) by' ⟨F.spot (u.box t) c i,0⟩) :
    False := by
  obtain ⟨same,mark⟩ := marks.copies
  subst C
  obtain ⟨place,box,tick⟩ := (mark.identifies alt).verified (A.legal _ qn)
  have alt' : Kit.Spin (R.rig K f T B) u t c i (z o).raw (v (q+1)).raw :=
    ⟨alt.active,alt.band,alt.turn⟩
  have rot : (R.active K f T B H).Rotation (f q) t (z o).raw (v (q+1)).raw :=
    (alt'.relabel box).rotation K H
  have cut := Device.preserved V.walk qn (V.step _ qn).1 (V.law.rotation incoming.chosen) rot
  have pos := Device.position V.law A G qn om cut (Z.step _ om).1 place.symm
  subst o
  have tick' : T=T' := by omega
  subst T'
  have agree : ∀ j, j≤q → (f j).bare=(g j).bare :=
    fun j e => Device.read_job V.law A G qn om cut (Z.step _ om).1 e e
  have newZ := restrict Z G om agree
  rw [same_spool f g] at paid
  exact Kit.different F (R.sections K f T B) V newZ A (G.trim om) qn (Nat.lt_succ_self q)
    ct ct' displays (compile agree) incoming back outgoing out alt'
    ⟨mark.legal,mark.lo,mark.hi,mark.present⟩ paid ax by' prev post rowX rowY

end
end Barrier.Rig

