import Triad.CompareTree

/-! The copied input chunk and carry suffice to force the final
counter value in a hypothetical turn at the end of the sweep. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {g s t : ℕ} {D : Mount Display g s t} {A : Stock D.K D.c} {d : Width}
  {X Y V W : Badge} {p : Job} {i j h : ℕ} {w : Demand} {z : Box} {u : Display}

theorem counter_range {c : Config} {x : ℕ} (low : x<c.A^c.k) (l : i<length c.k) :
    forward c.A i x<c.A^c.k := by
  unfold forward
  split
  · next e =>
    have t : (i-4)/2+1≤c.k := by unfold length at l;unfold commit at e;omega
    obtain ⟨a,u⟩ := Nat.exists_eq_add_of_le t
    have d : c.A^c.k=c.A^a*(radix c.A i*c.A) := by
      rw [u,pow_add,pow_succ,radix,mul_comm]
    have g : 0<radix c.A i := Nat.pow_pos c.pos
    rw [d,←Nat.div_lt_iff_lt_mul (Nat.mul_pos g c.pos),←Nat.div_div_eq_div_mul,
      Clock.add,Clock.change_high g,Nat.add_mul_div_left _ _ c.pos,
      Nat.div_eq_of_lt (Nat.mod_lt _ c.pos),Nat.zero_add,Nat.div_div_eq_div_mul,
      Nat.div_lt_iff_lt_mul (Nat.mul_pos g c.pos),←d]
    exact low
  exact low

theorem clock_out (x : Badge.Good A X) (y : Badge.Good A Y)
    (m : EndTransfer D.c i V W w) (f : SameStep D.c X Y V W)
    (u : X.sign=V.sign) (e : X.sign=D.c.mark i X.clock (D.c.signal X.light)) :
    Y.clock=carryOut D.c.A i X.clock V.sign := by
  have v := counter_diff (e.symm.trans (u.trans m.pre.2))
  have a := f.clock
  rw [m.count,←v] at a
  rw [←u,e,Config.mark,realized]
  exact counter_inj y.clock (counter_range x.clock m.valid) (sub_left_inj.mp a)

theorem end_stamp (m : EndTransfer D.c i V W w) :
    finalCode D.c i V w=stamp V.time (hidden V) (hidden W) V.sign W.sign w := by
  rw [finalCode,hidden,hidden,Badge.face,Badge.face,m.pre.1,m.post.1,m.latent,m.pre.2,
    m.post.2,m.count,m.light]
  rfl

theorem end_shift (l : Sufficient A d) (r : Listed D A d)
    (x : Badge.Good A X) (y : Badge.Good A Y) (a : Badge.Good A V) (b : Badge.Good A W)
    (m : EndTransfer D.c i V W w) (e : Difference D.c d X Y V W) :
    D.EndDiff (D.c.box i) (printAt D.c d W-printAt D.c d V) X Y i := by
  have t := final_next m
  obtain ⟨f,k⟩ := e.recover l x y a b t
  obtain ⟨s,v⟩ := moved_times a k t
  have g := f.lamps
  rw [m.light,sub_self] at g
  have u : X.sign=V.sign := (k.uncopy sign_inj).2.1
  have h : Y.sign=W.sign := (k.uncopy sign_inj).2.2.2
  refine ⟨m.valid,rfl,sub_eq_zero.mp g,?_,?_,?_⟩
  · refine ⟨V.clock,D.c.signal V.light,?_⟩
    have o : X.face.phase=V.face.phase := k.phases.1
    rw [Badge.form,u,o,m.pre.2,Badge.face,m.pre.1]
    rfl
  · refine ⟨W.clock,D.c.signal W.light,?_⟩
    have o : Y.face.phase=W.face.phase := k.phases.2
    rw [Badge.form,h,o,m.post.2,Badge.face,m.post.1]
    rfl
  refine ⟨tagOf x,tagOf y,hidden V,hidden W,V.sign,W.sign,V.time,w,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,
    ⟨m.valid,signCode,sign_inj,?_⟩,f.paid t m.pay s v,m.retired,clock_out x y m f u,?_⟩
  · unfold Moved tailFace Badge.face at k
    rw [m.pre.1,m.post.1] at k
    exact k
  rw [r.tail,←end_stamp (D:=D) m]
  exact sub_eq_iff_eq_add'.mpr (final_write a b m)

end
end Barrier.Lift.Wiring

