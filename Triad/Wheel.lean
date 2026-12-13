import Triad.LapCollision

/-! The m/2 successive laps. Their first old offsets are
p,p+2,...,p+m-2 with p either zero or one. -/
namespace Barrier.Lap
open Hooks Passage
variable {α : Type} {a : List α} {p l k : ℕ} {q r : Queue} {x y : U} {M N : Mark α}

theorem Plan.lap (h : Plan k x p q) (i : ℕ) : Plan k x (p+2*i) q :=
  { h with chosen := h.chosen.parity (by omega) }

theorem At.reduce (e : At N a x (l+(a.length+2)) q) : At N a x (l+2) q := by
  have d := e.2
  rw [key,show l+(a.length+2)=a.length+(l+2) by omega,
    ← List.rotate_rotate,List.rotate_length] at d
  exact ⟨e.1,d⟩

structure Sequence (a : List α) (x : U) (p : ℕ) (q : Queue) (k : ℕ) (M N : Mark α)
    (w : List (Move α)) : Prop where
  last : At N a x (p+2*k) q
  walk : Walk M.start w N.start
  count : w.length=k*(a.length+77)
  tax : (w.map Prod.snd).sum=k*60
  seen : ∀ r∈w, ∃ i<k, InLap a x (p+2*i) q r
  once : w.Pairwise separate

theorem consecutive (b : Base a) (h : Plan a.length x p q) (t : At M a x p q) (e : Ends q y)
    (c : p<2) (bound : 2*k≤a.length) : ∃ N w, Sequence a x p q k M N w := by
  induction k with
  | zero =>
    exact ⟨M,[],by simpa using t,.stop _,by simp,by simp,by simp,.nil⟩
  | succ k ih =>
    obtain ⟨K,w,f⟩ := ih (by omega)
    obtain ⟨P,v,s⟩ := lap b (h.lap k) f.last
    refine ⟨P,w++v,?_,f.walk.append s.walk,?_,?_,?_,?_⟩
    · rw [show p+2*(k+1)=p+2*k+2 by omega]
      exact s.last.reduce
    · rw [List.length_append,f.count,s.count,Nat.succ_mul]
    · rw [List.map_append,List.sum_append,f.tax,s.tax,Nat.succ_mul]
    · intro r m
      rcases List.mem_append.mp m with a|a
      · obtain ⟨i,l,d⟩ := f.seen _ a
        exact ⟨i,by omega,d⟩
      exact ⟨k,by omega,s.seen _ a⟩
    rw [List.pairwise_append]
    refine ⟨f.once,s.once,?_⟩
    intro r₁ m₁ r₂ m₂ eq
    obtain ⟨i,l,g⟩ := f.seen _ m₁
    have diff := (InLap.unique b (h.lap i) (fun _ => y) e e g (s.seen _ m₂) eq).2.2
    have z := b.distinct.rotate_congr (List.length_pos_iff.mp b.long) _ _ diff
    rw [Nat.mod_eq_of_lt (by omega : p+2*i<a.length),
      Nat.mod_eq_of_lt (by omega : p+2*k<a.length)] at z
    omega

structure Wheel (a : List α) (x : U) (p : ℕ) (q : Queue) (k : ℕ) (w : List (Move α)) : Prop where
  closed : ∃ B, Walk B w B
  count : w.length=k*(a.length+77)
  tax : (w.map Prod.snd).sum=60*k
  seen : ∀ r∈w, ∃ i<k, InLap a x (p+2*i) q r
  once : w.Pairwise separate

theorem wheel (b : Base a) (h : Plan a.length x p q) (e : Ends q y)
    (c : p<2) (m : a.length=2*k) : ∃ w, Wheel a x p q k w := by
  obtain ⟨M,t⟩ := h.make
  obtain ⟨N,w,r⟩ := consecutive b h t e c (le_of_eq m.symm)
  have g := r.last.2
  rw [key,show p+2*k=a.length+p by omega,← List.rotate_rotate,List.rotate_length] at g
  have eq := At.unique t ⟨r.last.1,g⟩
  exact ⟨w,⟨M.start,by have o := r.walk; rwa [← eq] at o⟩,r.count,by rw [r.tax,Nat.mul_comm],r.seen,r.once⟩

end Barrier.Lap

