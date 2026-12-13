import Triad.Finish
import Triad.Authentic

/-! A single comparison for final jobs. No common origin, common
time, or common ledger entries are required. -/
namespace Barrier.Tail.Setup
noncomputable section
open Marker Ledger Triad Circle
variable {α U D : Type*} {s t : ℕ} {P : Kit α U D s t} {c : Config}
  (a : Setup P c)

def lawful (c : Config) (i : ℕ) (x : Frame P) (sx : Store) :=
  Stage c.H x.time x.R (P.mass x.raw c.root) i sx

/-- All conditions are local at the two displayed signatures, at
the physical ledger and at the section printed on the site. -/
structure Marked (x y : Frame P) (sx sy : Store) (r i j : ℕ) (u : U) : Prop where
  holds : ∃ (b d : Marker.Tag Signature) (old new : Stream) (pre post : Signature)
      (T : ℕ) (w : Demand),
    c.Point r x.time x.clock x.B x.raw.val.light b ∧
    c.Point (i+1) y.time y.clock y.B y.raw.val.light d ∧
    c.Proposal b d j T old new pre post ∧
    Apply (x.time+r) sx sy w ∧ w.page.fresh=none ∧
    y.clock=carryOut c.A j x.clock pre ∧ u=a.assign j (stamp T old new pre post w)

variable {a} {r i j : ℕ} {u : U} {x y v z : Frame P} {sx sy sv : Store}
  {l m n : Site s t}

theorem Step.ledger (p : a.Step i m v y) (e : lawful c i v sv)
    (d : lawful c (i+1) y sy) :
    Apply (v.time+i) sv sy (bill c.H v.time v.R (P.mass v.raw c.root) i) := by
  unfold lawful at e d
  rw [p.time,p.file,← (p.turn.plain.elsewhere (c.other i)).2] at d
  have h := e.step
  have he : sy=next sv (v.time+i) none (pay (P.mass v.raw c.root) i) := by
    apply Ledger.Stage.unique d h
  rw [he]
  exact e.change

theorem same_request (out : a.Step r l x z) (back : a.Step i m v y)
    (rot : P.Plain (c.box j) u n x.raw y.raw) (mark : a.Marked x y sx sy r i j u)
    (paid : lawful c r x sx) (truePay : lawful c i v sv)
    (post : lawful c (i+1) y sy) :
    r=i ∧ i=j ∧ a.sectionAt r x=u ∧ a.sectionAt i v=u := by
  obtain ⟨b,d,old,new,pre,g,T,w,ha,hb,p,ap,nf,clk,eq⟩ := mark.holds
  obtain ⟨rj,ij,time,_⟩ := p.identify ha hb out.valid
  subst r
  subst j
  have inc := back.ledger truePay post
  have ok : sy.agrees (v.time+i+1) := by rw [← back.time]; exact post.physical.receipt
  rw [back.time] at time
  have mu := (rot.elsewhere (c.other i)).2.trans
    (back.turn.plain.elsewhere (c.other i)).2.symm
  unfold lawful at paid truePay
  rw [mu] at paid
  obtain ⟨file,pay⟩ := paid.shared truePay ap inc ok nf time
  rw [rot.unlit,back.time] at hb
  obtain ⟨h,cv,sec⟩ := p.correct ha hb clk pay
  have e := congrArg (backward c.A i) (cv.symm.trans back.clock)
  rw [reverse c.pos,reverse c.pos] at e
  have light := rot.unlit.symm.trans back.turn.plain.unlit
  have hid := h.trans back.hidden
  rw [eq,sec]
  rw [back.hidden,light,e]
  refine ⟨rfl,rfl,?_,rfl⟩
  unfold sectionAt info Config.request
  rw [file,mu,light,hid,e,bill_clock c.H _ _ i time]
  have t' : (x.time+i)%64=(v.time+i)%64 := by omega
  simp only [stamp,t',payment_time t']

theorem different (F : Floor U s t) (out : a.Step r l x z) (back : a.Step i m v y)
    (rot : P.Plain (c.box j) u n x.raw y.raw) (mark : a.Marked x y sx sy r i j u)
    (paid : lawful c r x sx) (truePay : lawful c i v sv)
    (post : lawful c (i+1) y sy) {ax by' : ℕ}
    (rows : Meeting ax (F.spot (c.box r) (a.sectionAt r x) l)
      (F.spot (c.box i) (a.sectionAt i v) m) by' (F.spot (c.box j) u n)) :
    False := by
  obtain ⟨eq,ej,p,q⟩ := same_request out back rot mark paid truePay post
  subst r
  subst j
  have x' := out.turn
  have v' := back.turn
  rw [p] at x'
  rw [q] at v'
  rw [p,q] at rows
  exact rot.separate F x' v' rows

end
end Barrier.Tail.Setup

