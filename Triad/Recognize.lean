import Triad.RecoverDisplay

/-! The header and parked phases alone locate both active levels.
Apply that first with zero temporary copies. Only then separate
the address and reveal the actual signatures. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

variable {d : Width}

def tagOf (a : Badge.Good A X) : Marker.Tag Signature :=
  ⟨X.face,X.B,X.sign,A.live _ a.B⟩

def hidden (X : Badge) := X.B X.face.phase

structure Next (V W : Badge) : Prop where
  time : W.time=(V.time+1)%64
  kind : V.place.kind≠W.place.kind
  phases : W.B=V.B
  levels : near V.place.level W.place.level

def tailFace (V W : Badge) := faceAt (V.time+1) W.place

abbrev Moved (a : Badge.Good A X) (b : Badge.Good A Y) (V W : Badge)
    (enc : Phase → Stream → Signature → Stream) :=
  Move enc (tagOf a) (tagOf b) V.face (tailFace V W) (hidden V) (hidden W) V.sign W.sign

theorem Next.swap (e : Next V W) :
    park W.face W.B-park V.face V.B=incAt V.face.phase (hidden V)-incAt W.face.phase (hidden W) := by
  funext i
  have h : V.face.phase≠W.face.phase := fun t => e.kind (congrArg Prod.fst t)
  by_cases t : i=V.face.phase
  · simp only [t,Pi.sub_apply,park,incAt,ite_true,ite_eq_right h,hidden,e.phases,sub_zero]
  by_cases u : i=W.face.phase
  · simp only [u,Pi.sub_apply,park,incAt,ite_true,ite_eq_right h.symm,hidden,e.phases]
  simp only [Pi.sub_apply,park,incAt,ite_eq_right u,ite_eq_right t,e.phases,sub_self]

theorem Main.move (b : Main c X Y V W) (t : Next V W) (x : Badge.Good A X) (y : Badge.Good A Y)
    (enc : Phase → Stream → Signature → Stream)
    (m : showAt Y.face (enc Y.face.phase (hidden Y) Y.sign) -
      showAt X.face (enc X.face.phase (hidden X) X.sign) =
      showAt W.face (enc W.face.phase (hidden W) W.sign) -
      showAt V.face (enc V.face.phase (hidden V) V.sign)) : Moved x y V W enc := by
  refine ⟨t.kind,rfl,?_,fun i => congrFun (b.latent.trans t.swap) i,?_⟩
  · have l : W.face.label=(tailFace V W).label := by
      simp only [Face.label,Badge.face,faceAt,tailFace,t.time,Nat.mod_mod]
    intro i
    have h := b.label
    rw [l] at h
    exact congrFun h i
  have eq : W.face.parity=(tailFace V W).parity := by
    change W.time%2=(V.time+1)%2
    have := t.time;omega
  have s : showAt W.face=showAt (tailFace V W) := by unfold showAt;rw [eq]
  rw [s] at m
  exact fun i => congrFun m i

theorem Difference.recover (e : Difference c d X Y V W) (l : Sufficient A d)
    (x : Badge.Good A X) (y : Badge.Good A Y) (a : Badge.Good A V) (b : Badge.Good A W)
    (t : Next V W) : SameStep c X Y V W ∧ Moved x y V W signCode := by
  have first : Moved x y V W (fun _ _ _ => 0) := by
    refine e.main.move t x y (fun _ _ _ => 0) ?_
    funext i; simp only [Pi.sub_apply,showAt,ite_self]
  have r := Move.phases first
  have g := e.split l x y a b (congrArg Prod.snd r.1) (congrArg Prod.snd r.2) t.levels
  exact ⟨g,e.main.move t x y _ g.mark⟩

end
end Barrier.Lift.Wiring

