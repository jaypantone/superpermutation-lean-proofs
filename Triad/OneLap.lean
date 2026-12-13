import Triad.LapKey

/-! Run a consecutive sublist of the resident queue, with a certificate
of the segment that supplies each row. -/
namespace Barrier.Lap
open Hooks Passage
variable {α : Type} {a : List α} {p : ℕ} {q u v : Queue} {x : U} {M N : Mark α}

structure Part (a : List α) (x : U) (p : ℕ) (u v : Queue) (M N : Mark α)
    (w : List (Move α)) : Prop where
  start : At M a x p (u++v)
  finish : At N a x (p+wt 2 u) (v++u)
  walk : Walk M.start w N.start
  count : w.length=draw u+7*u.length
  tax : (w.map Prod.snd).sum=4*u.length
  seen : ∀ r∈w, ∃ L, Offset a x p u v L ∧ L.Appears r
  once : w.Pairwise separate

theorem Offset.good (h : Offset a x p u v M) : M.Good a := by
  obtain ⟨_,_,_,_,k,_⟩ := h
  exact k

theorem run_part (b : Base a) (h : Plan a.length x p (u++v))
    (t : At M a x p (u++v)) :
    ∃ N w, Part a x p u v M N w := by
  induction u generalizing p v M with
  | nil =>
    refine ⟨M,[],t,?_,.stop _,by simp [draw],rfl,by simp,.nil⟩
    simpa [wt,draw] using t
  | cons c u ih =>
    obtain ⟨d,y⟩ := c
    have next : Plan a.length x (p+d+2) (u++(v++[(d,y)])) := by
      rw [List.cons_append] at h
      simpa using h.advance b.multiple
    obtain ⟨K,k⟩ := next.make
    have k' : At K a x (p+d+2) ((u++v)++[(d,y)]) := by simpa using k
    obtain ⟨f,F⟩ := Mark.path b t.1 k.1 (At.next t k')
    obtain ⟨N,w,r⟩ := ih next k
    have key : (M.A.length,M.y)=(d,y) := (List.cons.inj (congrArg Id.queue t.2)).1
    have z := Prod.mk.inj key
    refine ⟨N,f++w,t,?_,F.walk.append r.walk,?_,?_,?_,?_⟩
    · rw [show p+wt 2 ((d,y)::u)=p+d+2+wt 2 u by simp [wt,Nat.mul_succ];omega]
      simpa using r.finish
    · rw [List.length_append,F.count,r.count,z.1,draw_cons,List.length_cons,Nat.mul_succ]
      omega
    · rw [List.map_append,List.sum_append,F.toll,r.tax,List.length_cons,Nat.mul_succ]
      omega
    · intro s a'
      rcases List.mem_append.mp a' with j|j
      · exact ⟨M,Offset.first t,F.reps _ j⟩
      obtain ⟨L,l,m⟩ := r.seen _ j
      exact ⟨L,l.extend,m⟩
    rw [List.pairwise_append]
    refine ⟨F.distinct,r.once,?_⟩
    intro r₁ m₁ r₂ m₂ eq
    obtain ⟨L,l,m⟩ := r.seen _ m₂
    have id := Mark.Appears.key b t.1 l.good (F.reps _ m₁) m eq
    have name : M.y=L.y := (Prod.mk.inj (List.cons.inj (congrArg Id.queue id)).1).2
    have same := l.mentions
    rw [← name,z.2] at same
    have uniq : (y::(people u++people v)).Nodup := by simpa using h.nodup
    exact (List.nodup_cons.mp uniq).1 (List.mem_append_left _ same)

def InLap (a : List α) (x : U) (p : ℕ) (q : Queue) (r : Move α) :=
  ∃ L, Offset a x p q [] L ∧ L.Appears r

structure LapData (a : List α) (x : U) (p : ℕ) (q : Queue) (M N : Mark α)
    (w : List (Move α)) : Prop where
  last : At N a x (p+(a.length+2)) q
  walk : Walk M.start w N.start
  count : w.length=a.length+77
  tax : (w.map Prod.snd).sum=60
  seen : ∀ r∈w, InLap a x p q r
  once : w.Pairwise separate

theorem lap (b : Base a) (h : Plan a.length x p q) (t : At M a x p q) :
    ∃ N w, LapData a x p q M N w := by
  obtain ⟨N,w,r⟩ := run_part (u:=q) (v:=[]) b (by simpa using h) (by simpa using t)
  have z := h.mass
  have l := h.size
  exact ⟨_,_,by rw [← show wt 2 q=a.length+2 by unfold wt;omega];exact r.finish,r.walk,
    by rw [r.count];omega,by rw [r.tax,l],r.seen,r.once⟩

end Barrier.Lap

