import Triad.SeparateFields

/-! Recovery at a single cut. The path in a genuine location has
zero coordinates at and below the displayed level. -/
namespace Barrier.Lift.Wiring
noncomputable section
open Timeline Timeline.Job Marker Ledger Tail
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K : Arity} {c : Config} {A : Stock K c} {X Y V W : Badge}
  {i j k h r n m : ℕ} {p q : Job} {w v : Demand} {z : Box}

variable {d : Width}

theorem no_lower (a : Badge.Good A X) (l : i≤X.place.level) : X.place.path i=0 := by
  rcases a.place with ⟨p,_,h,_⟩|⟨j,_,h,_⟩
  · rw [h] at l ⊢
    exact ite_eq_right (not_lt.mpr l)
  rw [h];rfl

theorem same_place (a : Badge.Good A X) (b : Badge.Good A Y)
    (f : X.face=Y.face) (s : address X=address Y) : X.place=Y.place := by
  have k : X.place.kind=Y.place.kind := congrArg Face.kind f
  have l : X.place.level=Y.place.level := congrArg Face.level f
  have t (i) : placeAt X.place i=placeAt Y.place i := trits_inj (congrFun s i)
  have c : X.place.count=Y.place.count := by
    simpa only [placeAt,l,ite_true] using t X.place.level
  have p : X.place.path=Y.place.path := by
    funext i
    by_cases h : i≤X.place.level
    · rw [no_lower a h,no_lower b (l ▸ h)]
    simpa only [placeAt,ite_eq_right (show i≠X.place.level by omega),
      ite_eq_right (show i≠Y.place.level by omega)] using t i
  exact (show ∀ u v : Place, u.kind=v.kind → u.level=v.level → u.count=v.count → u.path=v.path → u=v
    from by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl rfl rfl rfl; rfl) _ _ k l c p

theorem same_page {x y : Copies} {t : ℕ} (e : x.logs t=y.logs t) (f : x.receipts t=y.receipts t) :
    x=y := by
  have r : x.recent=y.recent := code_injective (by simpa [Copies.logs] using congrFun e ((t+3)%4))
  have d : x.due=y.due := code_injective (by
    simpa only [Copies.logs,ite_eq_right (show (t+2)%4≠(t+3)%4 by omega),ite_true]
      using congrFun e ((t+2)%4))
  have p : x.receipt=y.receipt := code_injective (by
    simpa [Copies.receipts] using congrFun f ((t+1)%4))
  cases x;cases y;congr

theorem same_face (a : Badge.Good A X) (b : Badge.Good A Y)
    (h : unit X.face.label=unit Y.face.label) (e : park X.face X.B=park Y.face Y.B) :
    X.face=Y.face := by
  have label : X.face.label=Y.face.label := by
    by_contra t
    have q := congrFun h X.face.label
    simp [unit,t] at q
  have phase : X.face.phase=Y.face.phase := by
    by_contra t
    have q := congrFun e Y.face.phase
    simp only [park,ite_eq_right (Ne.symm t),ite_true] at q
    exact A.live _ a.B _ q
  have tim : X.time%64=Y.time%64 := congrArg Prod.fst label
  rw [Nat.mod_eq_of_lt a.time,Nat.mod_eq_of_lt b.time] at tim
  unfold Badge.face faceAt
  rw [tim,show X.place.kind=Y.place.kind from congrArg Prod.fst phase,
    show X.place.level=Y.place.level from congrArg Prod.snd phase]

theorem same_values (e : X.face=Y.face) (h : park X.face X.B=park Y.face Y.B)
    (t : shown X=shown Y) : X.B=Y.B ∧ X.sign=Y.sign := by
  unfold shown at t
  rw [e] at h t
  have z := congrFun t Y.face.parity
  simp only [showAt,ite_true] at z
  obtain ⟨m,n⟩ := sign_inj _ _ _ _ _ z
  refine ⟨?_,n⟩
  funext i
  by_cases r : i=Y.face.phase
  · rw [r,m]
  simpa only [park,ite_eq_right r] using congrFun h i

theorem Sufficient.inject (l : Sufficient A d) (a : Badge.Good A X) (b : Badge.Good A Y)
    (e : printAt c d X=printAt c d Y) : X=Y := by
  have f := e
  simp only [printAt,Prod.mk.injEq] at f
  obtain ⟨⟨h,p⟩,⟨r,_⟩,⟨t,u⟩,_⟩ := f
  have face := same_face a b h p
  have time : X.time=Y.time := congrArg Face.time face
  obtain ⟨m,y,v,w⟩ := l.raw a b (congrArg Face.level face) e
  obtain ⟨g,s⟩ := same_values face p y
  have loc := same_place a b face m
  have clock := counter_inj a.clock b.clock t
  unfold records at v
  unfold stubs at w
  rw [time] at v w
  have page := same_page v w
  have store : X.log=Y.log := by
    exact (show ∀ i j : Store, i.page=j.page → i.R=j.R → i=j from by
      rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl;rfl) _ _ page u
  cases X; cases Y
  exact Badge.mk.injEq .. |>.mpr ⟨time,g,clock,r,loc,s,store⟩

def readCounter (c : Config) (x : Display) : ℕ :=
  if h : ∃ i, i<c.A^c.k ∧ counter c i=x.2.2.1.1 then h.choose else 0

theorem readCounter_print (a : Badge.Good A X) :
    readCounter c (printAt c d X)=X.clock := by
  have h : ∃ i, i<c.A^c.k ∧ counter c i=(printAt c d X).2.2.1.1 := ⟨_,a.clock,rfl⟩
  rw [readCounter,dite_eq_left h]
  exact counter_inj h.choose_spec.1 a.clock h.choose_spec.2

end
end Barrier.Lift.Wiring

